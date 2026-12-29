import Mathlib
import Conjectures.PaperProblems.CycleEdgeBudget.EGReview.Transport

namespace CyclePartitionProof

/-!
Convert disjoint cycle covers and a small leftover graph into a single
partition, transferring the cycles onto precisely their own edge sets.
-/

namespace EGReview
open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V}
  {E : Finset (Sym2 V)} {m n : ℕ}

omit [DecidableEq V] in
private theorem exact_edges (he : (E : Set (Sym2 V)) ⊆ H.edgeSet) :
    (fromEdgeSet (E : Set (Sym2 V))).edgeSet = (E : Set (Sym2 V)) :=
  by
    rw [edgeSet_fromEdgeSet]
    exact Set.ext fun _ => ⟨fun hx => hx.1, fun hx =>
      ⟨hx, H.edgeSet_subset_compl_diagSet (he hx)⟩⟩

/-- Restore any finite cover by pairwise edge-disjoint cycles in an
ambient graph, provided all their edges belong to the target graph. -/
theorem Parts.add_cycles (G : SimpleGraph V) (he : (E : Set (Sym2 V)) ⊆ H.edgeSet)
    (hcover : ∃ C : Fin m → Finset (Sym2 V),
      (∀ i, ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ C i = p.edges.toFinset) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧ E = univ.biUnion C)
    (h : Parts (H.deleteEdges E) n) : Parts H (n + m) := by
  let J := fromEdgeSet (E : Set (Sym2 V))
  have hj : J.edgeSet = E := exact_edges he
  have hle : J ≤ H := edgeSet_subset_edgeSet.mp (hj ▸ he)
  obtain ⟨C, hc, hd, hE⟩ := hcover
  have hparts : Parts J m := by
    refine ⟨(univ : Finset (Fin m)).toList.map C, by simp, ?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (univ : Finset (Fin m)).nodup_toList.pairwise_of_forall_ne (fun _ _ _ _ hij => hd hij)
    · intro e
      rw [hj, mem_coe, hE]
      simp
    · intro S hs
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
      obtain ⟨v, p, hp, hpi⟩ := hc i
      have hsub : ∀ e, e ∈ p.edges → e ∈ J.edgeSet := by
        rw [hj, hE]
        intro e he
        exact mem_biUnion.mpr ⟨i, mem_univ _, hpi.symm ▸ List.mem_toFinset.mpr he⟩
      exact .inr ⟨v, p.transfer J hsub, (Walk.isCycle_transfer hsub).mpr hp,
        by rw [Walk.edges_transfer, hpi]⟩
  change Parts (H \ J) n at h
  have hu := h.sup hparts disjoint_sdiff_self_left
  rwa [sdiff_sup_cancel hle] at hu

variable [Fintype V]

/-- Join the two closure families and a recursive partition on the
vertices outside X, leaving the spare edges for the next scale. -/
theorem piece_cost (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (S C D : Finset (Sym2 V)) (a b : ℕ) (hsmall : S.card ≤ X.card)
    (hS : S ⊆ G.edgeFinset)
    (hC : ∃ P : Fin a → Finset (Sym2 V),
      (∀ i, ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ P i = p.edges.toFinset) ∧
      (Pairwise fun i j => Disjoint (P i) (P j)) ∧ C = univ.biUnion P)
    (hD : ∃ P : Fin b → Finset (Sym2 V),
      (∀ i, ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ P i = p.edges.toFinset) ∧
      (Pairwise fun i j => Disjoint (P i) (P j)) ∧ D = univ.biUnion P)
    (hc : C ⊆ G.edgeFinset \ S) (hd : D ⊆ (G.edgeFinset \ S) \ C)
    (hleft : ∀ e ∈ ((G.edgeFinset \ S) \ C) \ D, ¬ ∃ v ∈ X, v ∈ e)
    (hcost : (a : ℝ) + b + 80 * (univ \ X).card ≤ 1.06 * Fintype.card V)
    (hrec : ∀ K : SimpleGraph (↑(univ \ X) : Set V), Parts K (80 * (univ \ X).card)) :
    ∃ R : SimpleGraph V, R ≤ G ∧ R.edgeSet = (S : Set (Sym2 V)) ∧
      R.edgeSet.ncard ≤ Fintype.card V ∧
      ∃ k : ℕ, Parts (G \ R) k ∧ (k : ℝ) ≤ 1.06 * Fintype.card V := by
  let R := fromEdgeSet (S : Set (Sym2 V))
  have hs : (S : Set (Sym2 V)) ⊆ G.edgeSet :=
    fun _ he => mem_edgeFinset.mp (hS he)
  have hr : R.edgeSet = S := exact_edges hs
  have hle : R ≤ G := edgeSet_subset_edgeSet.mp (hr ▸ hs)
  let U := univ \ X
  let H := G.deleteEdges S
  let J := H.deleteEdges C
  let K := J.deleteEdges D
  have heC : (C : Set (Sym2 V)) ⊆ H.edgeSet := by
    intro e he
    apply mem_edgeFinset.mp
    unfold H
    rw [edgeFinset_deleteEdges]
    exact hc he
  have heD : (D : Set (Sym2 V)) ⊆ J.edgeSet := by
    intro e he
    apply mem_edgeFinset.mp
    unfold J H
    rw [edgeFinset_deleteEdges, edgeFinset_deleteEdges]
    exact hd he
  have hk : K.support ⊆ (U : Set V) := by
    rintro u ⟨v, huv⟩
    have hm : s(u, v) ∈ K.edgeFinset := mem_edgeFinset.mpr huv
    unfold K J H at hm
    rw [edgeFinset_deleteEdges, edgeFinset_deleteEdges, edgeFinset_deleteEdges] at hm
    exact mem_sdiff.mpr ⟨mem_univ _, fun hx => hleft _ hm ⟨u, hx, by simp⟩⟩
  have hK : Parts K (80 * U.card) := (hrec _).of_induce hk
  have hJ := Parts.add_cycles G heD hD hK
  have hH := Parts.add_cycles G heC hC hJ
  refine ⟨R, hle, hr, ?_, _, hH, ?_⟩
  · rw [hr, Set.ncard_coe_finset]
    exact hsmall.trans (card_le_univ X)
  · dsimp only [U]
    push_cast
    linarith

end EGReview

end CyclePartitionProof
