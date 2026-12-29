import Conjectures.PaperProblems.CycleEdgeBudget.EGScale.Quotient

namespace CyclePartitionProof

/-!
# One batch, with all side and quotient costs

The base edges are partitioned exactly, whether or not the initial
colouring has isolated vertices or empty active classes.
-/

open Finset SimpleGraph

namespace EGScale.Deferred

open PrefixSelection.Folding EGScale.Routing PrefixSelection.Routing

universe u
variable {rate : ℕ}
variable {V : Type u} {I A : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
  {G H : SimpleGraph V} [DecidableRel H.Adj] {c : V → I} {C : Finset I}
  {k b : ℕ} {Z : A → Zone G k (2*b) b} {low : V → Prop} {Y : Finset V}

theorem Partition.budget (h : Partition H c C k)
    (sub : H ≤ G) (support : H.support ⊆ (Y : Set V)) (size : Y.card ≤ b)
    (own : ∀ i ∈ C, ∃ t, fibre c i ⊆ (Z t).pts) (cap : ∀ v ∈ active c C, low v) :
    Design Z low (C.biUnion fun i => edgeList (side H c k i)) (35/32*(active c C).card) := by
  let S i := edgeList (side H c k i)
  have each (i) (hi : i ∈ C) : Design Z low (S i) (35/32*(fibre c i).card) := by
    obtain ⟨t,ht⟩ := own _ hi
    obtain ⟨P⟩ := h.trim hi
    exact SidePlan.design P t ht
      (fun v hv => cap _ (mem_filter.mpr ⟨mem_univ _,(mem_fibre.mp hv).symm ▸ hi⟩))
      sub support size
  have apart (i) (hi : i ∈ C) (j) (hj : j ∈ C) (hne : i ≠ j) :
      Disjoint (S i) (S j) := by
    refine Finset.disjoint_left.mpr fun e he he' => ?_
    induction e using Sym2.ind with
    | _ x y =>
      exact hne (h.unique _ hi _ hj x y ((in_edgeList _ _).mp he) ((in_edgeList _ _).mp he'))
  have total : (∑ i ∈ C, (fibre c i).card) = (active c C).card := by
    unfold fibre active
    rw [sum_card_fiberwise_eq_card_filter]
  have plan := Design.combine C S (fun i => 35/32*(fibre c i).card) each apart
  rw [← Finset.mul_sum,← Nat.cast_sum,total] at plan
  exact plan

theorem budget (hk : 1 ≤ k)
    (sub : H ≤ G) (support : H.support ⊆ (Y : Set V)) (size : Y.card ≤ b)
    (sm : Small.{u} rate b)
    (inside : active c C ⊆ Y) (own : ∀ i ∈ C, ∃ t, fibre c i ⊆ (Z t).pts)
    (cap : ∀ v ∈ active c C, low v)
    (hd : ∀ i ∈ C, ∀ v, c v = i → H.degree v ≤ k)
    (wide : ∀ i ∈ C, 16384000*k^2 ≤ (fibre c i).card) :
    Design Z low (edgeList H)
      (rate * (Y.card : ℝ) - (rate*0.936 - 35/32)*(active c C).card) := by
  obtain ⟨h,f,hf,_,save⟩ := prepare H c C hk hd wide
  let K := retained H c C k
  let sides := C.biUnion fun i => edgeList (side H c k i)
  have le : K ≤ H := fun _ _ e => e.1
  have incl : K.support ⊆ (Y : Set V) := by
    intro v hv
    obtain ⟨w,hw⟩ := K.mem_support.mp hv
    exact support (le hw).left_mem_support
  have quotient_cost := Legal.design hf (le.trans sub) incl size sm inside own cap save
  have sides_cost := Partition.budget h sub support size own cap
  have disj : Disjoint (edgeList K) sides := by
    refine Finset.disjoint_left.mpr fun e hm hr => ?_
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp hr
    induction e using Sym2.ind with
    | _ x y =>
      exact h.excluded _ hi x y ((in_edgeList _ _).mp he) ((in_edgeList _ _).mp hm)
  have total : edgeList H = edgeList K ∪ sides := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [sides,mem_union,mem_biUnion,in_edgeList,SimpleGraph.mem_edgeSet]
      exact h.split _ _
  rw [total]
  exact (quotient_cost.union sides_cost disj).mono (by linarith)

end EGScale.Deferred

/-!
# Active classes in a batch

A vertex of the batch belongs to at most one selected class because the
routing pieces are disjoint. The unselected vertices get a separate
inactive colour. Empty classes incur no size condition.
-/

open Finset SimpleGraph

namespace EGScale.Deferred

open PrefixSelection.Folding EGScale.Routing PrefixSelection.Routing

universe u
variable {rate : ℕ}
variable {V : Type u} {A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] {G H : SimpleGraph V}
    {k b : ℕ} {Z : A → Zone G k (2*b) b} {low : V → Prop}
    {Y : Finset V}

omit [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] in
private lemma assign (X : A → Finset V)
    (apart : Pairwise fun i j => Disjoint (X i) (X j)) :
    ∃ c : V → Option A, ∀ t v, c v = some t ↔ v ∈ X t := by
  classical
  let c (v) := if h : ∃ t, v ∈ X t then some h.choose else none
  refine ⟨c,?_⟩
  intro t v
  unfold c
  split
  next h =>
    rw [Option.some.injEq]
    constructor
    · intro he
      exact he ▸ h.choose_spec
    · intro hv
      by_contra hn
      exact Finset.disjoint_left.mp (apart hn) h.choose_spec hv
  next h =>
    exact ⟨(fun he => nomatch he),fun hv => (h ⟨t,hv⟩).elim⟩

theorem labelled [DecidableRel H.Adj] (hk : 1 ≤ k)
    (sub : H ≤ G) (support : H.support ⊆ (Y : Set V)) (size : Y.card ≤ b)
    (sm : Small.{u} rate b)
    (sep : Pairwise fun i j => Disjoint (Z i).pts (Z j).pts)
    (X : A → Finset V) (inside : ∀ t, X t ⊆ Y) (own : ∀ t, X t ⊆ (Z t).pts)
    (cap : ∀ t v, v ∈ X t → low v) (hd : ∀ t v, v ∈ X t → H.degree v ≤ k)
    (wide : ∀ t, X t = ∅ ∨ 16384000*k^2 ≤ (X t).card) :
    Design Z low (edgeList H)
      (rate * (Y.card : ℝ) - (rate*0.936 - 35/32)*∑ t, ((X t).card : ℝ)) := by
  have apart : Pairwise fun i j => Disjoint (X i) (X j) :=
    fun i j h => (sep h).mono (own i) (own j)
  obtain ⟨c,hc⟩ := assign X apart
  let C : Finset (Option A) := (univ.filter fun t => X t ≠ ∅).image some
  have fibres (t) : fibre c (some t) = X t := by
    ext v
    exact mem_fibre.trans (hc t v)
  have ha (v) : v ∈ active c C ↔ ∃ t, v ∈ X t := by
    constructor
    · intro hv
      obtain ⟨t,_,ht⟩ := mem_image.mp (mem_filter.mp hv).2
      exact ⟨t,(hc _ _).mp ht.symm⟩
    · rintro ⟨t,ht⟩
      have ne : X t ≠ ∅ := nonempty_iff_ne_empty.mp ⟨v,ht⟩
      exact mem_filter.mpr ⟨mem_univ _,mem_image.mpr
        ⟨t,mem_filter.mpr ⟨mem_univ _,ne⟩,((hc _ _).mpr ht).symm⟩⟩
  have eq : active c C = univ.biUnion X := by
    ext v
    simp only [ha,mem_biUnion,mem_univ,true_and]
  have count : ((active c C).card : ℝ) = ∑ t, ((X t).card : ℝ) := by
    rw [eq,card_biUnion (fun i _ j _ h => apart h),Nat.cast_sum]
  rw [← count]
  refine budget hk sub support size sm ?_ ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨t,ht⟩ := (ha _).mp hv
    exact inside _ ht
  · intro i hi
    obtain ⟨t,_,rfl⟩ := mem_image.mp hi
    exact ⟨t,by rw [fibres]; exact own _⟩
  · intro v hv
    obtain ⟨t,ht⟩ := (ha _).mp hv
    exact cap t v ht
  · intro i hi v hv
    obtain ⟨t,_,rfl⟩ := mem_image.mp hi
    exact hd _ _ ((hc _ _).mp hv)
  · intro i hi
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
    rw [fibres]
    exact (wide t).resolve_left (mem_filter.mp ht).2

end EGScale.Deferred

/-!
# A joint folding step across overlapping batches

Different batches may contain the same vertex. Their edges are disjoint.
Requests from all batches are routed simultaneously in the disjoint
pieces, which may have different sizes, supplies and path length bounds.
No bound on the sum of the batch degrees is needed away from active points.
-/

open Finset SimpleGraph

namespace EGScale.Deferred

open PrefixSelection.Folding EGScale.Routing PrefixSelection.Routing

universe u
variable {rate : ℕ}
variable {V : Type u} {I A : Type*} [Fintype V] [DecidableEq V]
    [Fintype I] [Fintype A] [DecidableEq A]
    {G : SimpleGraph V} {k b : ℕ}

theorem joint (J : SimpleGraph V) [DecidableRel J.Adj] (sub : J ≤ G)
    (hk : 1 ≤ k) (sm : Small.{u} rate b)
    (Y : I → Finset V) (H : I → SimpleGraph V)
    (size : ∀ i, (Y i).card ≤ b)
    (support : ∀ i, (H i).support ⊆ (Y i : Set V))
    (apart : Pairwise fun i j => Disjoint (H i) (H j))
    (all : ∀ e, e ∈ J.edgeSet ↔ ∃ i, e ∈ (H i).edgeSet)
    (Z : A → Zone G k (2*b) b)
    (sep : Pairwise fun t s => Disjoint (Z t).pts (Z s).pts)
    (fresh : ∀ t e, e ∈ (Z t).graph.edgeSet → Sym2.map Subtype.val e ∉ J.edgeSet)
    (X : I → A → Finset V)
    (inside : ∀ i t, X i t ⊆ Y i) (own : ∀ i t, X i t ⊆ (Z t).pts)
    (cap : ∀ i t v, v ∈ X i t → J.degree v ≤ k)
    (wide : ∀ i t, X i t = ∅ ∨ 16384000*k^2 ≤ (X i t).card) :
    ∃ (F : ∀ t, Finset (Sym2 ↥(Z t).pts)) (L : SimpleGraph V) (n : ℕ),
      (∀ t e, e ∈ F t → e ∈ (Z t).graph.edgeSet) ∧
      (∀ t v, 4*(adjacentIn (F t) v).card ≤ (Z t).d+8+4*k) ∧
      (∀ e, e ∈ L.edgeSet ↔ e ∈ J.edgeSet ∨ ∃ t, e ∈ (F t).image (Sym2.map Subtype.val)) ∧
      Parts L n ∧ (n : ℝ) ≤ rate * (∑ i, ((Y i).card : ℝ)) -
        (rate*0.936 - 35/32)*(∑ i, ∑ t, ((X i t).card : ℝ)) := by
  classical
  let low (v) := J.degree v ≤ k
  let cost (i) := rate * ((Y i).card : ℝ) - (rate*0.936 - 35/32)*(∑ t, ((X i t).card : ℝ))
  have each (i) (_ : i ∈ univ) : Design Z low (edgeList (H i)) (cost i) := by
    have le : H i ≤ J := fun x y h => (all s(x,y)).mpr ⟨i,h⟩
    exact labelled hk (le.trans sub) (support i) (size i) sm sep (X i)
      (inside i) (own i) (cap i)
      (fun t v hv => ((H i).degree_le_of_le le).trans (cap i t v hv)) (wide i)
  have disj (i) (_ : i ∈ univ) (j) (_ : j ∈ univ) (h : i ≠ j) :
      Disjoint (edgeList (H i)) (edgeList (H j)) :=
    Finset.disjoint_left.mpr fun e hi hj => Set.disjoint_left.mp
      (SimpleGraph.disjoint_edgeSet.mpr (apart h)) ((in_edgeList _ _).mp hi)
        ((in_edgeList _ _).mp hj)
  have plan := Design.combine univ (fun i => edgeList (H i)) cost each disj
  have eq : univ.biUnion (fun i => edgeList (H i)) = edgeList J := by
    ext e
    simp only [mem_biUnion,mem_univ,true_and,in_edgeList,all]
  simp only [eq,cost,sum_sub_distrib,← Finset.mul_sum] at plan
  have bound (v) (hv : low v) : (adjacentIn (edgeList J) v).card ≤ k := by
    apply le_trans _ hv
    rw [← J.card_neighborFinset_eq_degree]
    exact card_le_card fun w hw => (J.mem_neighborFinset v w).mpr
      ((in_edgeList _ _).mp (mem_adjacentIn.mp hw))
  obtain ⟨F,L,n,valid,degree,he,parts,price⟩ := plan.assemble
    (fun e he => edgeSet_mono sub ((in_edgeList _ _).mp he)) bound sep
    (fun t e he h => fresh t e he ((in_edgeList _ _).mp h))
  exact ⟨F,L,n,valid,degree,by simpa only [in_edgeList] using he,parts,price⟩

end EGScale.Deferred

end CyclePartitionProof
