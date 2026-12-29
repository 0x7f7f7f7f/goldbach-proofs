import Conjectures.PaperProblems.CycleEdgeBudget.PrefixSelection.Closure

namespace CyclePartitionProof

/-!
# Closing paths through marked edges

A path outside the second sample gets one marked edge at each end. Its
representatives may coincide. If they do, the two marks complete a simple
cycle. Otherwise the new part is routed entirely inside the second sample.
-/

open Finset SimpleGraph

namespace PrefixSelection.Routing

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {m : ℕ}

abbrev Query (V : Type*) (m : ℕ) := Fin m → Demand V (Fin m)

def ends (q : Query V m) (v : V) : Finset (Fin m) :=
  univ.filter fun i => v = (q i).src ∨ v = (q i).dst

variable {q : Query V m} {v : V} {i j : Fin m} {f g : V → V}

@[simp] lemma mem_ends :
    i ∈ ends q v ↔ v = (q i).src ∨ v = (q i).dst := by simp [ends]

def rep (q : Query V m) (f g : V → V) (i : Fin m) (v : V) : V :=
  if ∃ j ∈ ends q v, j < i then g v else f v

lemma rep_first (h : hits q univ v ≤ 1) (hi : i ∈ ends q v) :
    rep q f g i v = f v := by
  apply ite_eq_right
  rintro ⟨j,hj,hlt⟩
  exact hlt.ne (card_le_one.mp (show (ends q v).card ≤ 1 from h) j hj i hi)

lemma rep_ne (h : hits q univ v ≤ 2) (hi : i ∈ ends q v) (hj : j ∈ ends q v)
    (hij : i ≠ j) (hne : f v ≠ g v) : rep q f g i v ≠ rep q f g j v := by
  have step (a b : Fin m) (ha : a ∈ ends q v) (hb : b ∈ ends q v) (hlt : a < b) :
      rep q f g a v ≠ rep q f g b v := by
    have hf : ¬ ∃ c ∈ ends q v, c < a := by
      rintro ⟨c,hc,hca⟩
      have h1 : ((ends q v).erase b).card ≤ 1 := by
        rw [card_erase_of_mem hb]
        change (ends q v).card ≤ 2 at h
        omega
      exact hca.ne (card_le_one.mp h1 c (mem_erase.mpr ⟨(hca.trans hlt).ne,hc⟩) a
        (mem_erase.mpr ⟨hlt.ne,ha⟩))
    have hg : ∃ c ∈ ends q v, c < b := ⟨_,ha,hlt⟩
    unfold rep
    rw [ite_eq_right hf,ite_eq_left hg]
    exact hne
  rcases lt_or_gt_of_ne hij with hlt|hlt
  · exact step _ _ hi hj hlt
  · exact (step _ _ hj hi hlt).symm

variable [Fintype V] {B : Finset V} {k : ℕ} {P : Paths G q} {E : Finset (Sym2 V)}

structure Assigned (G : SimpleGraph V) (B : Finset V) (E : Finset (Sym2 V))
    (q : Query V m) (P : Paths G q) (f g : V → V) (k : ℕ) : Prop where
  paths : OpenFamily G B E q P
  bound : ∀ v, hits q univ v ≤ 2
  marks : Marks G B k f g

namespace Assigned

theorem valid (A : Assigned G B E q P f g k) (hi : i ∈ ends q v) :
    v ∉ B ∧ rep q f g i v ∈ B ∧ G.Adj v (rep q f g i v) ∧
      s(v,rep q f g i v) ∈ marked B f g := by
  have hv : v ∉ B := by
    rcases mem_ends.mp hi with rfl|rfl
    · exact (clear_ends (A.paths.outside i)).1
    · exact (clear_ends (A.paths.outside i)).2
  obtain ⟨hf,hg,_⟩ := A.marks.choices v hv
  refine ⟨hv,?_,?_,mem_biUnion.mpr ⟨v,mem_sdiff.mpr ⟨mem_univ _,hv⟩,?_⟩⟩
  · unfold rep
    split
    exacts [hg.1,hf.1]
  · unfold rep
    split
    exacts [hg.2,hf.2]
  · unfold rep
    split <;> simp

theorem inject (A : Assigned G B E q P f g k) (hi : i ∈ ends q v)
    (hj : j ∈ ends q v) (he : rep q f g i v = rep q f g j v) : i = j := by
  by_contra hn
  exact rep_ne (A.bound v) hi hj hn (A.marks.choices v (A.valid hi).1).2.2 he

end Assigned

def links (q : Query V m) (f g : V → V) (i : Fin m) : Finset (Sym2 V) :=
  {s((q i).src,rep q f g i (q i).src),s((q i).dst,rep q f g i (q i).dst)}

omit [Fintype V] in
lemma mem_links {e : Sym2 V} :
    e ∈ links q f g i ↔ ∃ v, i ∈ ends q v ∧ e = s(v,rep q f g i v) := by
  constructor
  · intro he
    rcases mem_insert.mp he with rfl | he
    · exact ⟨_,mem_ends.mpr (Or.inl rfl),rfl⟩
    · exact ⟨_,mem_ends.mpr (Or.inr rfl),mem_singleton.mp he⟩
  · rintro ⟨v,hv,rfl⟩
    rcases mem_ends.mp hv with rfl|rfl <;> simp [links]

namespace Assigned

theorem cross (A : Assigned G B E q P f g k) {e : Sym2 V}
    (he : e ∈ links q f g i) :
    e ∈ marked B f g ∧ Touches B e ∧ ¬ Internal B e := by
  obtain ⟨v,hv,rfl⟩ := mem_links.mp he
  obtain ⟨ho,hr,_,hm⟩ := A.valid hv
  exact ⟨hm,⟨_,hr,by simp⟩,fun h => ho (h v (by simp))⟩

theorem apart (A : Assigned G B E q P f g k) :
    Pairwise fun i j => Disjoint (links q f g i) (links q f g j) := by
  intro i j hne
  apply Finset.disjoint_left.mpr
  intro e hi hj
  obtain ⟨v,hv,rfl⟩ := mem_links.mp hi
  obtain ⟨w,hw,he⟩ := mem_links.mp hj
  rcases Sym2.eq_iff.mp he with ⟨rfl,he⟩|⟨he,_⟩
  · exact hne (A.inject hv hw he)
  · exact (A.valid hv).1 (he.symm ▸ (A.valid hw).2.1)

theorem unique_link (A : Assigned G B E q P f g k) (h : hits q univ v = 1)
    {w : V} : s(v,w) ∈ univ.biUnion (links q f g) ↔ w = f v := by
  have hc : (ends q v).card = 1 := h
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (ends q v).card by omega)
  have hv := (A.valid hi).1
  constructor
  · intro he
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp he
    obtain ⟨z,hz,hh⟩ := mem_links.mp hj
    rcases Sym2.eq_iff.mp hh with ⟨rfl,he⟩|⟨he,_⟩
    · exact he.trans (rep_first h.le hz)
    · exact (hv (he.symm ▸ (A.valid hz).2.1)).elim
  · rintro rfl
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_links.mpr ⟨v,hi,
      by rw [rep_first h.le hi]⟩⟩

end Assigned

def distinct (q : Query V m) (f g : V → V) (i : Fin m) : Prop :=
  rep q f g i (q i).src ≠ rep q f g i (q i).dst

instance (q : Query V m) (f g : V → V) : DecidablePred (distinct q f g) :=
  fun _ => inferInstanceAs (Decidable (_ ≠ _))

abbrev Work (q : Query V m) (f g : V → V) := {i // distinct q f g i}

def req (q : Query V m) (f g : V → V) (i : Work q f g) :
    Demand V (Fin m) :=
  ⟨_,_,i.property,∅,i.val⟩

namespace Assigned

theorem request_load (A : Assigned G B E q P f g k) (hk : 2 ≤ k) (z : V) :
    hits (req q f g) univ z ≤ k := by
  let pick (i : Work q f g) :=
    if z = (req q f g i).src then (q i.val).src else (q i.val).dst
  let S := univ.filter fun i => z = (req q f g i).src ∨ z = (req q f g i).dst
  have valid (i : Work q f g) (hi : i ∈ S) :
      i.val ∈ ends q (pick i) ∧ z = rep q f g i.val (pick i) := by
    unfold pick
    split
    · exact ⟨mem_ends.mpr (Or.inl rfl),by assumption⟩
    · rename_i hn
      exact ⟨mem_ends.mpr (Or.inr rfl), (mem_filter.mp hi).2.resolve_left hn⟩
  have sub : S.image pick ⊆ adjacentIn (marked B f g) z := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    obtain ⟨h1,h2⟩ := valid i hi
    rw [mem_adjacentIn,Sym2.eq_swap,h2]
    exact (A.valid h1).2.2.2
  have inj : Set.InjOn pick S := by
    intro i hi j hj he
    obtain ⟨hi',ei⟩ := valid i hi
    obtain ⟨hj',ej⟩ := valid j hj
    rw [he] at hi' ei
    exact Subtype.ext (A.inject hi' hj' (ei.symm.trans ej))
  calc
    _ = S.card := rfl
    _ = (S.image pick).card := (card_image_of_injOn inj).symm
    _ ≤ _ := (card_le_card sub).trans (A.marks.degree hk z)

end Assigned
omit [Fintype V] in
theorem pad {x y u v : V} (hxy : x ≠ y) (hx : x ∉ B) (hy : y ∉ B)
    (hxu : G.Adj x u) (hyv : G.Adj y v) {p : G.Walk u v}
    (hp : p.IsPath) (hs : ∀ z ∈ p.support, z ∈ B) :
    ∃ r : G.Walk x y, r.IsPath ∧ 2 ≤ r.length ∧ inside r ⊆ B ∧
      used r = {s(x,u),s(y,v)} ∪ used p := by
  let r := (Walk.cons hxu p).concat hyv.symm
  have hn : x ∉ p.support := fun h => hx (hs _ h)
  have hn' : y ∉ (Walk.cons hxu p).support := by
    simp [hxy.symm,show y ∉ p.support from fun h => hy (hs _ h)]
  refine ⟨r,(hp.cons hn).concat hn' _,?_,?_,?_⟩
  · simp [r]
  · intro z hz
    obtain ⟨hzy,hzx,hmem⟩ := mem_inside.mp hz
    exact hs _ (by simpa [r,hzy,hzx] using hmem)
  · ext e
    simp [r,← Sym2.eq_swap (a := y) (b := v)]
    tauto

omit [Fintype V] in
theorem edge_internal {x y : V} {p : G.Walk x y} (hs : ∀ z ∈ p.support, z ∈ B)
    {e : Sym2 V} (he : e ∈ used p) : Internal B e := by
  intro v hv
  exact hs _ (Walk.mem_support_iff_exists_mem_edges.mpr (Or.inr ⟨e,mem_used.mp he,hv⟩))


variable [DecidableRel G.Adj] {d L : ℕ}

theorem Supply.route_marks (S : Supply G B d L) (A : Assigned G B E q P f g k)
    (hk : 2 ≤ k) (hmin : 32 ≤ d) (hwidth : 16*(k+L+1) ≤ d)
    (harea : 64*(m*L) ≤ d*d) :
    ∃ R : Finset (Sym2 V), Cover G (E ∪ (univ.biUnion (links q f g) ∪ R)) m ∧
      (∀ e ∈ R, Internal B e) := by
  have hcard : (univ : Finset (Work q f g)).card ≤ m := by
    simpa using (Fintype.card_le_of_injective
      (fun i : Work q f g => i.val) Subtype.val_injective)
  obtain ⟨Q,hQ,_⟩ := S.pack (req q f g) univ ∅ (b := 1) (z := 0) (Δ := 0) hmin
    (by simpa using hwidth) ((Nat.mul_le_mul_left 64 (Nat.mul_le_mul_right L hcard)).trans
      harea) (A.request_load hk) (by simp [adjacentIn]) (by simp [req]) (by
      intro i _
      apply card_le_one.mpr
      intro j hj l hl
      exact Subtype.ext ((mem_filter.mp hj).2.symm.trans (mem_filter.mp hl).2))
  let U (i : Fin m) := rep q f g i (q i).src
  let W (i : Fin m) := rep q f g i (q i).dst
  have left (i : Fin m) := A.valid (i := i) (mem_ends.mpr (Or.inl rfl))
  have right (i : Fin m) := A.valid (i := i) (mem_ends.mpr (Or.inr rfl))
  have one (i : Fin m) :
      ∃ p : G.Walk (U i) (W i), p.IsPath ∧ (∀ z ∈ p.support, z ∈ B) ∧
        (∀ e ∈ used p, ∃ j : Work q f g, j.val = i ∧ e ∈ used (Q j)) := by
    by_cases h : distinct q f g i
    · let j : Work q f g := ⟨i,h⟩
      have hj := hQ.valid j (mem_univ _)
      refine ⟨Q j,hj.simple,?_,fun e he => ⟨j,rfl,he⟩⟩
      intro z hz
      by_cases hu : z = U i
      · rw [hu]
        exact (left i).2.1
      by_cases hw : z = W i
      · rw [hw]
        exact (right i).2.1
      exact hj.sampled (mem_inside.mpr ⟨hw,hu,hz⟩)
    · have he : W i = U i := (not_ne_iff.mp h).symm
      rw [he]
      refine ⟨Walk.nil,by simp,?_,by simp⟩
      intro z hz
      rw [show z = U i by simpa using hz]
      exact (left i).2.1
  choose R hR using one
  have padAll (i : Fin m) :=
    pad (q i).ne (left i).1 (right i).1 (left i).2.2.1 (right i).2.2.1
      (hR i).1 (hR i).2.1
  choose T hT using padAll
  have deep (i) (e) (he : e ∈ used (R i)) : Internal B e :=
    edge_internal (hR i).2.1 he
  have dcross (i j : Fin m) : Disjoint (links q f g i) (used (R j)) :=
    Finset.disjoint_left.mpr fun _ he hr => (A.cross he).2.2 (deep _ _ hr)
  have teq (i) : used (T i) = links q f g i ∪ used (R i) := (hT i).2.2.2
  have apart : Pairwise fun i j => Disjoint (used (T i)) (used (T j)) := by
    intro i j hij
    rw [teq,teq]
    refine Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨A.apart hij,dcross i j⟩,
        Finset.disjoint_union_right.mpr ⟨(dcross j i).symm,?_⟩⟩
    apply Finset.disjoint_left.mpr
    intro e hi hj
    obtain ⟨a,ha,ha'⟩ := (hR i).2.2 e hi
    obtain ⟨b,hb,hb'⟩ := (hR j).2.2 e hj
    exact Finset.disjoint_left.mp (hQ.separate a (mem_univ _) b (mem_univ _)
      (fun h => hij (ha.symm.trans ((congrArg Subtype.val h).trans hb)))) ha' hb'
  have touch (e) (he : e ∈ edges (q := q) univ T) : Touches B e := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    rw [teq] at hi
    rcases mem_union.mp hi with h|h
    · exact (A.cross h).2.1
    · induction e using Sym2.ind with
      | _ v w => exact ⟨v,deep i _ h _ (by simp),by simp⟩
  have htot : edges (q := q) univ T =
      univ.biUnion (links q f g) ∪ univ.biUnion (fun i => used (R i)) := by
    ext
    simp only [edges,mem_biUnion,teq,mem_univ,true_and,mem_union,exists_or]
  refine ⟨univ.biUnion (fun i => used (R i)),?_,?_⟩
  · rw [← htot]
    exact A.paths.complete T (fun i => (hT i).1) (fun i => (hT i).2.1)
      (fun i => (hT i).2.2.1) apart touch
  · intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    exact deep i e hi

end PrefixSelection.Routing

end CyclePartitionProof
