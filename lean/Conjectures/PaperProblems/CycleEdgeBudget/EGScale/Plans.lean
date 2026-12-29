import Conjectures.PaperProblems.CycleEdgeBudget.EGScale.Joint
import Conjectures.PaperProblems.CycleEdgeBudget.PrefixSelection.Closure

namespace CyclePartitionProof

/-!
# Deferred partitions

A packet is one prospective part and all its requests. Its base edges
are fixed before any routing takes place. A distinct request at a given
vertex consumes a distinct incidence of a base edge, even across batches.
-/

open Finset SimpleGraph

namespace EGScale.Deferred

open EGScale.Routing PrefixSelection.Routing

universe u
variable {V : Type u} {A : Type*} [DecidableEq V] {G : SimpleGraph V}
  {k z b : ℕ}

def Parts (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ L : List (Finset (Sym2 V)), L.length ≤ n ∧ L.Pairwise Disjoint ∧
    (∀ e, e ∈ G.edgeSet ↔ ∃ S ∈ L, e ∈ S) ∧
    ∀ S ∈ L, S.card = 1 ∨ Cycle G S

def endAt (v : V) (d : Demand V Unit) : Prop := v = d.src ∨ v = d.dst

structure Packet (Z : A → Zone G k z b) (low : V → Prop) where
  base : Finset (Sym2 V)
  index : Type u
  [finite : Fintype index]
  small : Fintype.card index ≤ b
  ask : index → Demand V Unit
  limit : ∀ i, (ask i).avoid.card ≤ z
  own : ∀ i, ∃ t, (Z t).owns (ask i)
  source : ∀ i v, endAt v (ask i) → low v ∧ ∃ w, s(v,w) ∈ base
  unique : ∀ i j v, endAt v (ask i) → endAt v (ask j) → i = j
  finish : ∀ Q : Paths G ask, Delivered ask Q →
    (base ∪ edges univ Q).card = 1 ∨ Cycle G (base ∪ edges univ Q)

instance packetFintype {Z : A → Zone G k z b} {low : V → Prop} (P : Packet Z low) :
    Fintype P.index := P.finite

variable {Z : A → Zone G k z b} {low : V → Prop} {E F : Finset (Sym2 V)} {r s : ℝ}

def Design (Z : A → Zone G k z b) (low : V → Prop)
    (E : Finset (Sym2 V)) (r : ℝ) : Prop :=
  ∃ L : List (Packet Z low), (L.length : ℝ) ≤ r ∧
    (L.Pairwise fun x y => Disjoint x.base y.base) ∧
    ∀ e, e ∈ E ↔ ∃ x ∈ L, e ∈ x.base

namespace Design

lemma mono (h : Design Z low E r) (hrs : r ≤ s) : Design Z low E s := by
  obtain ⟨L,hL,hp,he⟩ := h
  exact ⟨L,hL.trans hrs,hp,he⟩

lemma empty : Design Z low ∅ 0 := ⟨[],by simp⟩

lemma one (p : Packet Z low) : Design Z low p.base 1 := ⟨[p],by simp⟩

lemma union (h : Design Z low E r) (h' : Design Z low F s)
    (hd : Disjoint E F) : Design Z low (E ∪ F) (r+s) := by
  obtain ⟨L,hl,pl,el⟩ := h
  obtain ⟨R,hr,pr,er⟩ := h'
  refine ⟨L ++ R,by simpa using add_le_add hl hr,List.pairwise_append.mpr
    ⟨pl,pr,?_⟩,?_⟩
  · intro x hx y hy
    exact Finset.disjoint_left.mpr fun e h1 h2 => Finset.disjoint_left.mp hd
      ((el e).mpr ⟨x,hx,h1⟩) ((er e).mpr ⟨y,hy,h2⟩)
  · intro e
    simp only [mem_union,el,er,List.mem_append]
    grind

lemma combine {I : Type*} (S : Finset I) (F : I → Finset (Sym2 V)) (cost : I → ℝ)
    (each : ∀ i ∈ S, Design Z low (F i) (cost i))
    (apart : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (F i) (F j)) :
    Design Z low (S.biUnion F) (∑ i ∈ S, cost i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (empty (Z := Z) (low := low))
  | @insert i S hi ih =>
    have inside (j) (hj : j ∈ S) : j ∈ insert i S := mem_insert_of_mem hj
    rw [biUnion_insert, sum_insert hi]
    refine (each _ (mem_insert_self _ _)).union
      (ih (fun j hj => each _ (inside j hj))
        (fun j hj t ht => apart _ (inside j hj) _ (inside t ht))) ?_
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp he'
    exact Finset.disjoint_left.mp (apart i (mem_insert_self _ _) j (inside _ hj)
      (fun h => hi (h ▸ hj))) he hj'

lemma single (e : Sym2 V) : Design Z low {e} 1 := by
  let P : Packet Z low := {
    base := {e}
    index := ULift.{u} Empty
    small := by simp
    ask := fun i => i.down.elim
    limit := fun i => i.down.elim
    own := fun i => i.down.elim
    source := fun i => i.down.elim
    unique := fun i => i.down.elim
    finish := by
      intro Q _
      left
      simp [edges]
  }
  exact one P

lemma singles (E : Finset (Sym2 V)) : Design Z low E E.card := by
  simpa using (combine E (fun e => {e}) (fun _ => 1) (Z := Z) (low := low)
    (fun e _ => single e) (fun e _ f _ h => by simp [h]))

variable {x y : V}

private lemma endpoint {p : G.Walk x y} (hn : x ≠ y) (v : V)
    (hv : v = x ∨ v = y) : ∃ w, s(v,w) ∈ used p := by
  have hv' : v ∈ p.support := by
    rcases hv with rfl | rfl
    · exact p.start_mem_support
    · exact p.end_mem_support
  obtain ⟨e,he,hv⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil
    (Walk.not_nil_of_ne hn)).mp hv'
  induction e using Sym2.ind with
  | _ a b =>
    rcases Sym2.mem_iff.mp hv with rfl|rfl
    · exact ⟨_,mem_used.mpr he⟩
    · exact ⟨a,by rw [Sym2.eq_swap]; exact mem_used.mpr he⟩

lemma path (p : G.Walk x y) (hp : p.IsPath) (hn : x ≠ y)
    (src : low x) (dst : low y) (t : A) (hx : x ∈ (Z t).pts) (hy : y ∈ (Z t).pts)
    (size : p.support.toFinset.card ≤ z) (hb : 1 ≤ b) : Design Z low (used p) 1 := by
  let q : ULift.{u} Unit → Demand V Unit := fun _ => ⟨x,y,hn,p.support.toFinset,()⟩
  let i : ULift.{u} Unit := ⟨()⟩
  let P : Packet Z low := {
    base := used p
    index := ULift.{u} Unit
    small := by simpa using hb
    ask := q
    limit := fun _ => size
    own := fun _ => ⟨t,hx,hy⟩
    source := by
      intro a v hv
      refine ⟨?_,endpoint hn v hv⟩
      change v = x ∨ v = y at hv
      rcases hv with rfl | rfl
      · exact src
      · exact dst
    unique := fun a c _ _ _ => Subsingleton.elim a c
    finish := by
      intro Q h
      right
      have he : edges univ Q = used (Q i) := by
        ext e
        constructor
        · intro he
          obtain ⟨a,_,ha⟩ := mem_biUnion.mp he
          obtain rfl := Subsingleton.elim a i
          exact ha
        · exact fun he => mem_biUnion.mpr ⟨i,mem_univ _,he⟩
      have hc : Clear (inside (Q i)) p :=
        fun v hv hm => Finset.disjoint_left.mp (h.avoid i) hm (List.mem_toFinset.mpr hv)
      rw [he]
      exact ⟨_,_,joined_cycle hc hp (h.path i) (h.length i) subset_rfl,joined_edges.symm⟩
  }
  exact one P

end Design
end EGScale.Deferred

/-!
# Dispatching the requests of all prospective parts

The requests are tagged by their desired output part. The incidence
bound is computed against the union of all base edges, so that overlap
of the batch vertex sets is immaterial.
-/

open Finset SimpleGraph

namespace EGScale.Deferred

open EGScale.Routing PrefixSelection.Routing

universe u
variable {V : Type u} {A I : Type*} [DecidableEq V] {G : SimpleGraph V}
    {k z b : ℕ} {Z : A → Zone G k z b} {low : V → Prop}
    {E : Finset (Sym2 V)}

namespace Packet

abbrev Ticket (P : I → Packet Z low) := Σ i, (P i).index

def orders (P : I → Packet Z low) (a : Ticket P) : Demand V I :=
  ⟨_,_,((P a.fst).ask a.snd).ne,((P a.fst).ask a.snd).avoid,a.fst⟩

def read (P : I → Packet Z low) (Q : Paths G (orders P)) (i : I) :
    Paths G (P i).ask := fun j => Q ⟨i,j⟩

variable {P : I → Packet Z low} {Q : Paths G (orders P)}

lemma restrict (h : Delivered (orders P) Q) (i : I) :
    Delivered (P i).ask (read P Q i) := by
  refine ⟨fun j => h.path ⟨i,j⟩,fun j => h.length ⟨i,j⟩,fun j => h.avoid ⟨i,j⟩,?_,?_⟩
  · intro a c hac
    exact h.apart (show (⟨i,a⟩ : Ticket P) ≠ ⟨i,c⟩ by simpa using hac)
  · intro a c hac _
    exact h.team ⟨i,a⟩ ⟨i,c⟩ (by simpa using hac) rfl

variable [Fintype I] [DecidableEq I]

lemma size (P : I → Packet Z low) (a : Ticket P) :
    (univ.filter fun c => (orders P a).team = (orders P c).team).card ≤ b := by
  classical
  let f (j : (P a.fst).index) : Ticket P := ⟨a.fst,j⟩
  have sub : (univ.filter fun c => (orders P a).team = (orders P c).team) ⊆
      univ.image f := by
    rintro ⟨i,j⟩ h
    have he : a.fst = i := (mem_filter.mp h).2
    subst i
    exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans
    ((card_univ).le.trans (P a.fst).small))

omit [DecidableEq I] in
lemma load [Fintype V]
    (apart : Pairwise fun i j => Disjoint (P i).base (P j).base)
    (sub : ∀ i, (P i).base ⊆ E)
    (cap : ∀ v, low v → (adjacentIn E v).card ≤ k) (v : V) :
    hits (orders P) univ v ≤ k := by
  let S := univ.filter fun c => v = (orders P c).src ∨ v = (orders P c).dst
  have pick (c : Ticket P) (hc : c ∈ S) :=
    (P c.fst).source c.snd v (mem_filter.mp hc).2
  by_cases hv : low v
  case neg =>
    have empty : S = ∅ := eq_empty_iff_forall_notMem.mpr fun c hc => hv (pick c hc).1
    change S.card ≤ k
    rw [empty,card_empty]
    exact Nat.zero_le _
  let _ : Nonempty V := ⟨v⟩
  choose! w hw using fun c hc => (pick c hc).2
  have incl : S.image w ⊆ adjacentIn E v := by
    intro x hx
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hx
    exact mem_adjacentIn.mpr (sub _ (hw c hc))
  have inj : Set.InjOn w S := by
    rintro ⟨i,a⟩ ha ⟨j,c⟩ hc he
    have eq : i = j := by
      by_contra hn
      have hm := hw _ ha
      rw [he] at hm
      exact Finset.disjoint_left.mp (apart hn) hm (hw _ hc)
    subst j
    have heq : a = c := (P i).unique a c v (mem_filter.mp ha).2 (mem_filter.mp hc).2
    subst c
    rfl
  exact (card_image_of_injOn inj).symm.le.trans ((card_le_card incl).trans (cap v hv))

def output (P : I → Packet Z low) (Q : Paths G (orders P)) (i : I) :=
  (P i).base ∪ edges univ (read P Q i)

omit [DecidableEq I] in
theorem output_edges (base : ∀ e, e ∈ E ↔ ∃ i, e ∈ (P i).base)
    (e : Sym2 V) :
    e ∈ E ∪ edges univ Q ↔ ∃ i, e ∈ output P Q i := by
  simp only [mem_union,base,edges,mem_biUnion,mem_univ,true_and,output,read]
  constructor
  · rintro (⟨i,h⟩|⟨⟨i,j⟩,h⟩)
    · exact ⟨i,Or.inl h⟩
    · exact ⟨i,Or.inr ⟨j,h⟩⟩
  · rintro ⟨i,h|⟨j,h⟩⟩
    · exact Or.inl ⟨i,h⟩
    · exact Or.inr ⟨⟨i,j⟩,h⟩

omit [DecidableEq I] in
theorem output_apart (h : Delivered (orders P) Q)
    (apart : Pairwise fun i j => Disjoint (P i).base (P j).base)
    (sub : ∀ i, (P i).base ⊆ E) (free : Disjoint E (edges univ Q)) :
    Pairwise fun i j => Disjoint (output P Q i) (output P Q j) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro e hi hj
  have total (t : I) (he : e ∈ edges univ (read P Q t)) : e ∈ edges univ Q := by
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨⟨t,a⟩,mem_univ _,ha⟩
  rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
  · exact Finset.disjoint_left.mp (apart hij) hi hj
  · exact Finset.disjoint_left.mp free (sub i hi) (total j hj)
  · exact Finset.disjoint_left.mp free (sub j hj) (total i hi)
  · obtain ⟨a,_,ha⟩ := mem_biUnion.mp hi
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp hj
    exact Finset.disjoint_left.mp (h.apart
      (show (⟨i,a⟩ : Ticket P) ≠ ⟨j,c⟩ from fun e => hij (congrArg Sigma.fst e))) ha hc

end Packet

end EGScale.Deferred

/-!
# Assembling a deferred partition

Only a degree bound on vertices which can be endpoints is needed.
Every reserved edge is accounted for on its own piece's vertex type.
-/

open Finset SimpleGraph

namespace EGScale.Deferred

open EGScale.Routing PrefixSelection.Routing

universe u
variable {V : Type u} {A : Type*} [DecidableEq V] {G : SimpleGraph V}
    {k z b : ℕ} {Z : A → Zone G k z b} {low : V → Prop}
    {E : Finset (Sym2 V)}

lemma parts_of_cover {m : ℕ} (C : Fin m → Finset (Sym2 V))
    (base : ∀ e ∈ E, e ∈ G.edgeSet)
    (each : ∀ i, (C i).card = 1 ∨ Cycle G (C i))
    (apart : Pairwise fun i j => Disjoint (C i) (C j))
    (all : ∀ e, e ∈ E ↔ ∃ i, e ∈ C i) :
    ∃ L : SimpleGraph V, (∀ e, e ∈ L.edgeSet ↔ e ∈ E) ∧ Parts L m := by
  let L := G.deleteEdges (↑E : Set (Sym2 V))ᶜ
  have el (e) : e ∈ L.edgeSet ↔ e ∈ E := by
    simp only [L,edgeSet_deleteEdges,Set.mem_sdiff,Set.mem_compl_iff,mem_coe,not_not]
    exact ⟨And.right,fun h => ⟨base e h,h⟩⟩
  refine ⟨L,el,List.ofFn C,by simp,List.pairwise_ofFn.mpr (fun _ _ h => apart h.ne),?_,?_⟩
  · intro e
    simp only [el,all,List.mem_ofFn]
    exact ⟨fun ⟨i,h⟩ => ⟨_,⟨i,rfl⟩,h⟩,fun ⟨_,⟨i,rfl⟩,h⟩ => ⟨i,h⟩⟩
  · intro S hS
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hS
    refine (each i).imp_right ?_
    rintro ⟨v,p,hp,he⟩
    have sub (e) (h : e ∈ p.edges) : e ∈ L.edgeSet :=
      (el _).mpr ((all _).mpr ⟨i,by rw [he]; exact mem_used.mpr h⟩)
    exact ⟨v,p.transfer L sub,hp.transfer sub,by simp [used,he]⟩

/-- Inputs include the disjointness of the base graph from the supply edges.
The output records the exact added edges and the charge to each supply. -/
def Assembled (Z : A → Zone G k z b) (E : Finset (Sym2 V)) (r : ℝ) : Prop :=
  ∃ (F : ∀ t, Finset (Sym2 ↥(Z t).pts)) (L : SimpleGraph V) (n : ℕ),
    (∀ t e, e ∈ F t → e ∈ (Z t).graph.edgeSet) ∧
    (∀ t v, 4*(adjacentIn (F t) v).card ≤ (Z t).d+8+4*k) ∧
    (∀ e, e ∈ L.edgeSet ↔ e ∈ E ∨ ∃ t, e ∈ (F t).image (Sym2.map Subtype.val)) ∧
    Parts L n ∧ (n : ℝ) ≤ r

lemma Design.index {r : ℝ} (h : Design Z low E r) :
    ∃ (m : ℕ) (P : Fin m → Packet Z low), (m : ℝ) ≤ r ∧
      (Pairwise fun i j => Disjoint (P i).base (P j).base) ∧
      ∀ e, e ∈ E ↔ ∃ i, e ∈ (P i).base := by
  obtain ⟨L,hsize,hsep,hall⟩ := h
  let P : Fin L.length → Packet Z low := L.get
  have he : List.ofFn P = L := List.ofFn_get L
  rw [← he,List.pairwise_ofFn] at hsep
  refine ⟨L.length,P,hsize,?_,?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact hsep h
    · exact (hsep h).symm
  · intro e
    rw [← he] at hall
    simp only [hall,List.mem_ofFn]
    exact ⟨fun ⟨_,⟨i,rfl⟩,h⟩ => ⟨i,h⟩,fun ⟨i,h⟩ => ⟨_,⟨i,rfl⟩,h⟩⟩

variable [DecidableEq A] [Fintype V]

theorem Design.assemble {r : ℝ} (h : Design Z low E r)
    (base : ∀ e ∈ E, e ∈ G.edgeSet)
    (cap : ∀ v, low v → (adjacentIn E v).card ≤ k)
    (sep : Pairwise fun i j => Disjoint (Z i).pts (Z j).pts)
    (fresh : ∀ t e, e ∈ (Z t).graph.edgeSet → Sym2.map Subtype.val e ∉ E) :
    Assembled Z E r := by
  classical
  obtain ⟨m,P,hm,hp,he⟩ := h.index
  have sub (i) : (P i).base ⊆ E := fun e hx => (he e).mpr ⟨i,hx⟩
  obtain ⟨Q,S,del,cert,all⟩ := Zone.joint Z sep (Packet.orders P)
    (fun a => by
      obtain ⟨t,h⟩ := (P a.fst).own a.snd
      exact ⟨t,h⟩)
    (Packet.load hp sub cap)
    (fun a => (P a.fst).limit a.snd) (Packet.size P)
  unfold Zone.Certificate at cert
  choose F valid eq deg using cert
  have disj : Disjoint E (edges univ Q) := by
    refine Finset.disjoint_left.mpr fun e he hr => ?_
    obtain ⟨t,ht⟩ := (all e).mp hr
    rw [← eq] at ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    exact fresh _ _ (valid t a ha) he
  have inside (e) (he : e ∈ E ∪ edges univ Q) : e ∈ G.edgeSet := by
    rcases mem_union.mp he with h|h
    · exact base e h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact (Q i).edges_subset_edgeSet (mem_used.mp hi)
  obtain ⟨L,hl,parts⟩ := parts_of_cover (Packet.output P Q) inside
    (fun i => (P i).finish _ (Packet.restrict del i))
    (Packet.output_apart del hp sub disj) (Packet.output_edges he)
  refine ⟨F,L,m,valid,deg,?_,parts,hm⟩
  intro e
  simp only [hl,mem_union,all,eq]

end EGScale.Deferred

end CyclePartitionProof
