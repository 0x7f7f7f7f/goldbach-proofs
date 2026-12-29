import Conjectures.PaperProblems.CycleEdgeBudget.PrefixSelection.PathRule

namespace CyclePartitionProof

/-!
# Closures for arbitrary edge-disjoint routing

These adapt the path arguments in PrefixSelection.Closure and
PrefixSelection.Anchors. Both calls use distinct team labels, empty
avoidance sets and at most one request per vertex on average. The paths
can now be chosen by dynamic expansion instead of a fixed ranking.
-/

open Finset SimpleGraph PrefixSelection.Routing

namespace EGSharp

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {m k : ℕ} {Z B : Finset V} {F E : Finset (Sym2 V)}
  {q : Query V m} {P : Paths G q} {f g : V → V}

def Joins (G : SimpleGraph V) (Z : Finset V) (k : ℕ) : Prop :=
  ∀ {I T : Type} [Fintype I] [DecidableEq I] [DecidableEq T]
    (w : I → Demand V T) (F : Finset (Sym2 V)),
    Fintype.card I ≤ Fintype.card V →
    (∀ v, hits w univ v ≤ k) → (∀ v, (adjacentIn F v).card ≤ k) →
    (∀ i, (w i).avoid = ∅) → Function.Injective (fun i => (w i).team) →
    ∃ (Q : Paths G w) (d L : ℕ), Packed w Z F d L univ Q

theorem Joins.close (S : Joins G Z k) (H : OpenFamily G Z E q P)
    (hm : m ≤ Fintype.card V)
    (hload : ∀ v, hits q univ v ≤ k) (hF : ∀ v, (adjacentIn F v).card ≤ k) :
    ∃ R : Finset (Sym2 V), Cover G (E ∪ R) m ∧ Disjoint R F ∧
      ∀ e ∈ R, Touches Z e := by
  obtain ⟨Q,_,_,hQ⟩ := S q F (by simpa using hm) hload hF H.allow
    (by intro i j h; simpa [H.labels] using h)
  have ht (e) (he : e ∈ edges univ Q) : Touches Z e := by
    obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp he
    exact (hQ.valid i hi).touches hi'
  refine ⟨edges univ Q,H.complete Q (fun i => (hQ.valid i (mem_univ _)).simple)
    (fun i => (hQ.valid i (mem_univ _)).low)
    (fun i => (hQ.valid i (mem_univ _)).sampled)
    (fun i j => hQ.separate i (mem_univ _) j (mem_univ _)) ht,?_,ht⟩
  refine Finset.disjoint_left.mpr ?_
  intro e he hf
  obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp he
  exact Finset.disjoint_left.mp (hQ.valid i hi).fresh hi' hf

theorem Joins.route_marks (S : Joins G B k) (A : Assigned G B E q P f g k)
    (hk : 2 ≤ k) (hm : m ≤ Fintype.card V) :
    ∃ R : Finset (Sym2 V), Cover G (E ∪ (univ.biUnion (links q f g) ∪ R)) m ∧
      ∀ e ∈ R, Internal B e := by
  have hcard : Fintype.card (Work q f g) ≤ Fintype.card V :=
    (Fintype.card_le_of_injective (fun i : Work q f g => i.val)
      Subtype.val_injective).trans (by simpa using hm)
  obtain ⟨Q,_,_,hQ⟩ := S (req q f g) ∅ hcard (A.request_load hk)
    (by simp [adjacentIn]) (by simp [req]) (by intro i j h; exact Subtype.ext h)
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

end EGSharp

end CyclePartitionProof
