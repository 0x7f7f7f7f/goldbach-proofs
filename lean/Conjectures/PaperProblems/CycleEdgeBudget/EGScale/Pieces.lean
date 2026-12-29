import Conjectures.PaperProblems.CycleEdgeBudget.EGScale.Profile
import Conjectures.PaperProblems.CycleEdgeBudget.EGPiece.Piece

namespace CyclePartitionProof

/-!
Convert the two closures into a decomposition of a piece with sparse
spares. The only remaining local input is the three-sample theorem.
-/

namespace EGScale
open Finset SimpleGraph EGReview
open PrefixSelection.Routing PrefixSelection.Routing.Growth

universe u

def SamplingRule : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {H p : ℝ}, Expands G H → 2 ≤ Fintype.card V → 0 < H → 0 < p → p ≤ 1/256 →
      2^22 * Real.log (2*size V)^2 ≤ p*H^2/size V →
      ∃ Z : Fin 3 → Finset V, Pairwise (fun i j => Disjoint (Z i) (Z j)) ∧
        ∀ i, EGSharp.Sample G p H (Z i)

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Join the two closure families and a recursive partition on the
vertices outside X, leaving the spare edges for the next scale. -/
private theorem close_piece {q : ℕ} {price : ℝ} (G : SimpleGraph V) [DecidableRel G.Adj]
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
    (hcost : (a : ℝ) + b + q * (univ \ X).card ≤ price * Fintype.card V)
    (hrec : ∀ K : SimpleGraph (↑(univ \ X) : Set V), Parts K (q * (univ \ X).card)) :
    ∃ R : SimpleGraph V, R ≤ G ∧ R.edgeSet = (S : Set (Sym2 V)) ∧
      R.edgeSet.ncard ≤ Fintype.card V ∧
      ∃ k : ℕ, Parts (G \ R) k ∧ (k : ℝ) ≤ price * Fintype.card V := by
  let R := fromEdgeSet (S : Set (Sym2 V))
  have hs : (S : Set (Sym2 V)) ⊆ G.edgeSet :=
    fun _ he => mem_edgeFinset.mp (hS he)
  have hr : R.edgeSet = S := by
    rw [edgeSet_fromEdgeSet]
    exact Set.ext fun _ => ⟨fun hx => hx.1, fun hx =>
      ⟨hx, G.edgeSet_subset_compl_diagSet (hs hx)⟩⟩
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
  have hK : Parts K (q * U.card) := (hrec _).of_induce hk
  have hJ := Parts.add_cycles G heD hD hK
  have hH := Parts.add_cycles G heC hC hJ
  refine ⟨R, hle, hr, ?_, _, hH, ?_⟩
  · rw [hr, Set.ncard_coe_finset]
    exact hsmall.trans (card_le_univ X)
  · dsimp only [U]
    push_cast
    linarith


private theorem reserve_degree {W : Type*} [Fintype W] [DecidableEq W]
    {E : SimpleGraph W} {S : Finset (Sym2 W)} {k : ℕ}
    (he : E.edgeSet = (S : Set (Sym2 W))) (hd : ∀ v, (adjacentIn S v).card ≤ k)
    (v : W) : (E.neighborSet v).ncard ≤ k := by
  have hn : E.neighborSet v = (adjacentIn S v : Set W) := by
    ext w
    change E.Adj v w ↔ w ∈ (adjacentIn S v : Set W)
    rw [← mem_edgeSet, he, Finset.mem_coe, Finset.mem_coe, mem_adjacentIn]
  rw [hn, Set.ncard_coe_finset]
  exact hd v


/-- Applying a known order bound to the unassigned vertex set does
not require smaller order of the complete expanding piece. -/
theorem piece_rule {n : ℕ} (choose : SamplingRule.{u}) (ih : Smaller.{u} n) :
    PieceRule.{u} n := by
  intro W fin dec hcard G adj p H he hb
  have hn : 2 ≤ Fintype.card W := by
    have hx : (2:ℝ) ≤ size W := by linarith only [hb.large,hb.range]
    exact_mod_cast (show (2:ℝ) ≤ Fintype.card W from hx)
  have hH : 0 < H := by linarith only [hb.large]
  have samples := choose W G he hn hH hb.pos hb.small hb.room
  obtain ⟨k,X,S,C,D,a,b,info,hk,hlt,hcost⟩ :=
    EGSharp.pieceFromTriple he hn hb.large hb.range hb.pos hb.small hb.power samples
  have hrec (K : SimpleGraph (↑(univ \ X) : Set W)) : Parts K (38 * (univ \ X).card) := by
    have heq : Fintype.card (↑(univ \ X) : Set W) = (univ \ X).card := Fintype.card_coe _
    simpa only [heq] using ih _ (heq.trans_lt (hlt.trans_le hcard)) K
  obtain ⟨E,hE,heq,hcnt,m,hp,hprice⟩ :=
    close_piece (q := 38) (price := 1 + 119*p) G X S C D a b
      info.small info.spare info.first info.second info.clear info.other info.left hcost hrec
  exact ⟨E,hE,hcnt,fun v => (Nat.cast_le.mpr (reserve_degree heq info.degree v)).trans hk,
    m,hp,hprice⟩

end EGScale

end CyclePartitionProof
