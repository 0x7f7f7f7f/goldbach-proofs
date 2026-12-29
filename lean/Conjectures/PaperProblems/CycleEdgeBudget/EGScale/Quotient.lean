import Conjectures.PaperProblems.CycleEdgeBudget.EGScale.Plans
import Conjectures.PaperProblems.CycleEdgeBudget.PrefixSelection.Batch

namespace CyclePartitionProof

/-!
# Making one packet per quotient cycle

The quotient can have many isolated vertices. For the number of requests
and the forbidden set, use only the vertices of the actual cycle.
-/

open Finset SimpleGraph

namespace EGScale.Deferred

open EGScale.Routing PrefixSelection.Routing PrefixSelection.Lift PrefixSelection.Lift.Ring

universe u
variable {V W : Type u} {A : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    {π : V → W} {R : Finset (Sym2 V)}
    {k b : ℕ} {Z : A → Zone G k (2*b) b} {low : V → Prop}

def Paired (Z : A → Zone G k (2*b) b) (low : V → Prop) (π : V → W) : Prop :=
  ∀ x y, x ≠ y → π x = π y → low x ∧ ∃ t, x ∈ (Z t).pts ∧ y ∈ (Z t).pts

variable [Fintype W]

private def tickets (J : Family H π R 1) (a : Request J) : Demand V Unit :=
  ⟨_,_,(job J a).ne,(job J a).avoid,()⟩

private lemma add_links (J : Family H π R 1)
    (hR : ∀ e ∈ R, e ∈ G.edgeSet) (inj : Set.InjOn (Sym2.map π) R)
    (Q : Paths G (tickets J)) (h : Delivered (tickets J) Q) :
    Cycle G (outerEdges J 0 ∪ edges univ Q) := by
  let U : Paths G (job J) := fun i => Q i
  have eq : edges univ Q = insideEdges U 0 := by
    ext e
    simp only [edges,mem_biUnion,mem_univ,true_and,inside_iff]
    exact ⟨fun ⟨i,hi⟩ => ⟨i,Subsingleton.elim _ _,hi⟩,fun ⟨i,_,hi⟩ => ⟨i,hi⟩⟩
  rw [eq]
  refine (J 0).ports.realize (J 0).cycle hR inj (fill U 0) ?_ ?_ ?_
  · intro j
    by_cases hj : different J (0,j)
    · rw [fill_true U hj]
      exact h.path ⟨(0,j),hj⟩
    · rw [fill_false U hj]
      simp
  · intro j _
    by_cases hj : different J (0,j)
    · rw [fill_true U hj]
      exact h.avoid ⟨(0,j),hj⟩
    · rw [fill_false U hj]
      simp [inside]
  · intro i _ j _ hij
    by_cases hi : different J (0,i)
    · rw [fill_true U hi]
      by_cases hj : different J (0,j)
      · rw [fill_true U hj]
        exact h.team ⟨(0,i),hi⟩ ⟨(0,j),hj⟩
          (fun e => hij (congrArg (fun a : Request J => a.val.2) e)) rfl
      · rw [fill_false U hj]
        simp [inside]
    · rw [fill_false U hi]
      simp [inside]

theorem ring_design (r : Ring H π R)
    (hR : ∀ e ∈ R, e ∈ G.edgeSet) (inj : Set.InjOn (Sym2.map π) R)
    (paired : Paired Z low π) (size : r.walk.support.toFinset.card ≤ b) :
    Design Z low (R.filter fun e => Sym2.map π e ∈ used r.walk) 1 := by
  let J : Family H π R 1 := fun _ => r
  have col (i : Request J) : π (job J i).src = π (job J i).dst :=
    (r.ports.first _).trans (r.ports.last _).symm
  have bound : Fintype.card (Request J) ≤ b := by
    let f (i : Request J) : ↥(r.walk.support.toFinset) :=
      ⟨i.val.2,List.mem_toFinset.mpr (on_cycle i)⟩
    have inj : Function.Injective f := fun _ _ he =>
      Subtype.ext (Prod.ext (Subsingleton.elim _ _) (congrArg Subtype.val he))
    exact (Fintype.card_le_of_injective f inj).trans (by rw [Fintype.card_coe]; exact size)
  let P : Packet Z low := {
    base := outerEdges J 0
    index := Request J
    small := bound
    ask := tickets J
    limit := by
      intro i
      change r.ports.ends.card ≤ 2*b
      apply (card_union_le _ _).trans
      exact (Nat.add_le_add card_image_le card_image_le).trans (by omega)
    own := fun i => (paired _ _ (job J i).ne (col i)).2
    source := by
      intro i v hv
      obtain ⟨_,w,hw,he⟩ := charged i hv
      refine ⟨?_,w,mem_filter.mpr ⟨hw,he⟩⟩
      change v = (job J i).src ∨ v = (job J i).dst at hv
      rcases hv with rfl|rfl
      · exact (paired _ _ (job J i).ne (col i)).1
      · exact (paired _ _ (job J i).ne.symm (col i).symm).1
    unique := fun i j v hi hj => Subtype.ext (Prod.ext (Subsingleton.elim _ _)
      ((charged i (v := v) hi).1.symm.trans (charged j (v := v) hj).1))
    finish := fun Q h => Or.inr (add_links J hR inj Q h)
  }
  exact Design.one P

end EGScale.Deferred

/-!
# Pulling back an arbitrary partition of a quotient

The induction hypothesis is needed only on a support of size at most
the batch cap. This avoids any restriction on ambient isolated vertices.
-/

open Finset SimpleGraph

namespace EGScale.Deferred

open EGScale.Routing PrefixSelection.Routing PrefixSelection.Lift

universe u
variable {rate : ℕ}
variable {V W : Type u} {A : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    {π : V → W} {R : Finset (Sym2 V)}
    {k b : ℕ} {Z : A → Zone G k (2*b) b} {low : V → Prop}

def Small (rate b : ℕ) : Prop :=
  ∀ (W : Type u) [Fintype W] [DecidableEq W] (H : SimpleGraph W) (D : Finset W),
    H.support ⊆ (D : Set W) → D.card ≤ b → Parts H (rate*D.card)

lemma Parts.index {m : ℕ} (h : Parts H m) :
    ∃ (l : ℕ) (C : Fin l → Finset (Sym2 W)), l ≤ m ∧ Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      (∀ e, e ∈ H.edgeSet ↔ ∃ i, e ∈ C i) ∧ ∀ i, (C i).card = 1 ∨ Cycle H (C i) := by
  obtain ⟨L,hm,hd,he,hc⟩ := h
  let C : Fin L.length → Finset (Sym2 W) := L.get
  have eq : List.ofFn C = L := List.ofFn_get L
  rw [← eq,List.pairwise_ofFn] at hd
  rw [← eq] at he hc
  refine ⟨_,C,hm,?_,?_,fun i => hc _ (List.mem_ofFn.mpr ⟨i,rfl⟩)⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact hd h
    · exact (hd h).symm
  · intro e
    simp only [he,List.mem_ofFn]
    exact ⟨fun ⟨_,⟨i,rfl⟩,h⟩ => ⟨i,h⟩,fun ⟨i,h⟩ => ⟨_,⟨i,rfl⟩,h⟩⟩

variable [Fintype W]

theorem pullback (sm : Small.{u} rate b) (paired : Paired Z low π)
    (surj : Function.Surjective π)
    (hR : ∀ e ∈ R, e ∈ G.edgeSet)
    (proj : Set.BijOn (Sym2.map π) ↑R H.edgeSet)
    (D : Finset W) (hs : H.support ⊆ (D : Set W)) (hd : D.card ≤ b) :
    Design Z low R (rate*D.card) := by
  obtain ⟨l,C,hl,hc,he,hpart⟩ := (sm W H D hs hd).index
  let F (i) := R.filter fun e => Sym2.map π e ∈ C i
  have part (i : Fin l) (_ : i ∈ univ) : Design Z low (F i) 1 := by
    rcases hpart i with h|h
    · have inj : Set.InjOn (Sym2.map π) (F i) :=
        proj.injOn.mono (show (↑(F i) : Set (Sym2 V)) ⊆ ↑R from
          fun _ he => (mem_filter.mp he).1)
      have sub : (F i).image (Sym2.map π) ⊆ C i := by
        intro e he
        obtain ⟨_,hr,rfl⟩ := mem_image.mp he
        exact (mem_filter.mp hr).2
      have le := card_le_card sub
      rw [card_image_of_injOn inj,h] at le
      exact (Design.singles _).mono (by exact_mod_cast le)
    · have rep (e : Sym2 W) (ho : e ∈ C i) : ∃ a ∈ R, Sym2.map π a = e :=
        proj.surjOn ((he e).mpr ⟨i,ho⟩)
      obtain ⟨r,hr⟩ := ring_of_cycle h surj rep
      have sub : r.walk.support.toFinset ⊆ D := by
        intro w hw
        obtain ⟨a,_,rfl⟩ := (Ports.both_darts r.cycle (List.mem_toFinset.mp hw)).1
        exact hs a.adj.left_mem_support
      simpa only [hr,F] using ring_design r hR proj.injOn paired ((card_le_card sub).trans hd)
  have apart (i) (_ : i ∈ univ) (j) (_ : j ∈ univ) (h : i ≠ j) :
      Disjoint (F i) (F j) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => Finset.disjoint_left.mp (hc h)
      (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have all : univ.biUnion F = R := by
    ext e
    constructor
    · intro h
      obtain ⟨_,_,hm⟩ := mem_biUnion.mp h
      exact (mem_filter.mp hm).1
    · intro h
      obtain ⟨i,hi⟩ := (he _).mp (proj.mapsTo h)
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨h,hi⟩⟩
  have plan := Design.combine univ F (fun _ => 1) part apart
  rw [all] at plan
  exact plan.mono (by simpa using (show (l : ℝ) ≤ rate*D.card by exact_mod_cast hl))

end EGScale.Deferred

/-!
# Folding a batch supported on a smaller vertex set

Use the identity off the active classes. In particular, the isolated
vertices outside the batch contribute no charge to the induction.
-/

open Finset SimpleGraph

namespace EGScale.Deferred

open PrefixSelection.Folding EGScale.Routing PrefixSelection.Routing

universe u
variable {rate : ℕ}
variable {V : Type u} {I A : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
  {G H : SimpleGraph V} {c : V → I} {C : Finset I} {f : V → V} {g k b : ℕ}
  {Z : A → Zone G k (2*b) b} {low : V → Prop} {Y : Finset V}

lemma Legal.collision (h : Legal H c C g f) {x y : V} (hne : x ≠ y)
    (he : project f x = project f y) : c x ∈ C ∧ c y = c x := by
  have eq : f x = f y := congrArg Subtype.val he
  have same : c y = c x := (h.colour y).symm.trans ((congrArg c eq.symm).trans (h.colour x))
  refine ⟨?_,same⟩
  by_contra hx
  have hy : c y ∉ C := same.symm ▸ hx
  exact hne ((h.outside x hx).symm.trans (eq.trans (h.outside y hy)))

lemma Legal.saved (h : Legal H c C g f)
    (sub : active c C ⊆ Y)
    (save : 1000 * Fintype.card ↥(carrier f) + 936 * (active c C).card ≤
      1000 * Fintype.card V) :
    1000 * (Y.image (project f)).card + 936 * (active c C).card ≤ 1000 * Y.card := by
  let T := univ \ Y
  have fixed (x) (hx : x ∈ T) (y) (he : project f x = project f y) : x = y := by
    by_contra hne
    exact (mem_sdiff.mp hx).2 (sub (mem_filter.mpr
      ⟨mem_univ _,(Legal.collision h hne he).1⟩))
  have inj : Set.InjOn (project f) T := fun _ hx _ _ he => fixed _ hx _ he
  have disj : Disjoint (T.image (project f)) (Y.image (project f)) := by
    refine Finset.disjoint_left.mpr fun v hv hw => ?_
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨y,hy,he⟩ := mem_image.mp hw
    obtain rfl := fixed _ hx _ he.symm
    exact (mem_sdiff.mp hx).2 hy
  have bound := card_le_univ (T.image (project f) ∪ Y.image (project f))
  rw [card_union_of_disjoint disj,card_image_of_injOn inj] at bound
  have eq : T.card = Fintype.card V - Y.card := by
    rw [show T = univ \ Y from rfl,card_sdiff_of_subset (subset_univ _),card_univ]
  omega

theorem Legal.design (h : Legal H c C g f)
    (sub : H ≤ G) (support : H.support ⊆ (Y : Set V)) (size : Y.card ≤ b)
    (sm : Small.{u} rate b)
    (inside : active c C ⊆ Y) (own : ∀ i ∈ C, ∃ t, fibre c i ⊆ (Z t).pts)
    (cap : ∀ v ∈ active c C, low v)
    (save : 1000 * Fintype.card ↥(carrier f) + 936 * (active c C).card ≤
      1000 * Fintype.card V) :
    Design Z low (edgeList H) (rate * (Y.card - (0.936 : ℝ)*(active c C).card)) := by
  let D := Y.image (project f)
  have hd : D.card ≤ b := card_image_le.trans size
  have supp : (quotient H f).support ⊆ (D : Set ↥(carrier f)) := by
    intro v hv
    obtain ⟨w,hw⟩ := (quotient H f).mem_support.mp hv
    rw [quotient,SimpleGraph.map_adj'] at hw
    obtain ⟨_,x,y,hxy,rfl,rfl⟩ := hw
    exact mem_image_of_mem _ (support hxy.left_mem_support)
  have pairs : Paired Z low (project f) := by
    intro x y hne he
    obtain ⟨hi,hy⟩ := Legal.collision h hne he
    obtain ⟨t,ht⟩ := own _ hi
    exact ⟨cap _ (mem_filter.mpr ⟨mem_univ _,hi⟩),t,
      ht (mem_fibre.mpr rfl),ht (mem_fibre.mpr hy)⟩
  have eq : (↑(edgeList H) : Set (Sym2 V)) = H.edgeSet := by ext; simp
  have proj : Set.BijOn (Sym2.map (project f)) ↑(edgeList H) (quotient H f).edgeSet :=
    eq.symm ▸ h.edge_bijective
  have embedded (e) (he : e ∈ edgeList H) : e ∈ G.edgeSet :=
    edgeSet_mono sub ((in_edgeList _ _).mp he)
  apply (pullback sm pairs (project_surjective f) embedded proj D supp hd).mono
  have bound : 1000 * (D.card : ℝ) + 936 * (active c C).card ≤ 1000 * Y.card := by
    exact_mod_cast Legal.saved h inside save
  linarith only [mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℝ) rate)]

end EGScale.Deferred

/-!
# Converting trimmed paths to routing packets

All positive paths have endpoints in one piece. A zero-length remnant
contributes neither requests nor edges, even if present in the original
path budget.
-/

open Finset SimpleGraph

namespace EGScale.Deferred

open PrefixSelection.Folding EGScale.Routing PrefixSelection.Routing

variable {V A : Type*} [DecidableEq V] {G H : SimpleGraph V} {k b : ℕ}
    {Z : A → Zone G k (2*b) b} {low : V → Prop}
    {X Y : Finset V} {F : Finset (Sym2 V)}

private theorem walk_design {x y} (p : H.Walk x y) (hp : p.IsPath)
    (hx : x ∈ X) (hy : y ∈ X) (t : A) (own : X ⊆ (Z t).pts) (cap : ∀ v ∈ X, low v)
    (sub : H ≤ G) (hs : H.support ⊆ (Y : Set V)) (size : Y.card ≤ b) :
    Design Z low (used p) 1 := by
  by_cases h : x = y
  · have hc := card_used p
    rw [Walk.length_eq_zero_iff.mpr (hp.nil_iff_eq.mpr h)] at hc
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)]
    exact Design.empty.mono zero_le_one
  have hv : p.support.toFinset ⊆ Y := by
    intro v hv
    apply hs
    rw [SimpleGraph.mem_support_iff_not_isIsolated]
    exact fun hi => Walk.not_nil_of_ne h (Walk.nil_of_isIsolated_of_mem_support
      hi (List.mem_toFinset.mp hv))
  have hb : 1 ≤ b := (card_pos.mpr ⟨x,hv (List.mem_toFinset.mpr p.start_mem_support)⟩).trans_le size
  have hz : (p.mapLe sub).support.toFinset.card ≤ 2*b := by
    rw [Walk.support_mapLe_eq_support]
    exact (card_le_card hv).trans (by omega)
  simpa only [used,Walk.edges_mapLe_eq_edges] using
    Design.path (p.mapLe sub) ((Walk.isPath_mapLe sub).mpr hp) h
      (cap _ hx) (cap _ hy) t (own hx) (own hy) hz hb

theorem SidePlan.design (P : SidePlan H X F)
    (t : A) (own : X ⊆ (Z t).pts) (cap : ∀ v ∈ X, low v)
    (sub : H ≤ G) (hs : H.support ⊆ (Y : Set V)) (size : Y.card ≤ b) :
    Design Z low F (35/32*X.card) := by
  let T (i) := used (P.walk i)
  let M := univ.biUnion T
  have each (i) (_ : i ∈ univ) : Design Z low (T i) 1 := by
    obtain ⟨hp,hx,hy,_⟩ := P.good i
    exact walk_design _ hp hx hy t own cap sub hs size
  have part := Design.combine univ T (fun _ => 1) each (fun _ _ _ _ hn => P.apart hn)
  have all := part.union (Design.singles (F \ M)) (by
    exact Finset.disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h)
  have hM : M ⊆ F := by
    intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    exact (P.good i).2.2.2 hi
  have eq : univ.biUnion T ∪ (F \ M) = F := by
    change M ∪ (F \ M) = F
    exact union_sdiff_of_subset hM
  rw [eq] at all
  have cost : (32 : ℝ)*(P.m + ((F \ M).card : ℝ)) ≤ 35*X.card := by
    exact_mod_cast (show 32 * (P.m + (F \ M).card) ≤ 35 * X.card from P.cost)
  apply all.mono
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  linarith

end EGScale.Deferred

end CyclePartitionProof
