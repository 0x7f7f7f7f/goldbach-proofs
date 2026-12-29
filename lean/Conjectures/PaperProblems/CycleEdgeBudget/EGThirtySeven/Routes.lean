import Conjectures.PaperProblems.CycleEdgeBudget.EGThirtySeven.Loss
import Conjectures.PaperProblems.CycleEdgeBudget.PrefixSelection.Stability

namespace CyclePartitionProof

/-!
The nonspare graph tolerates a second edge deletion at each vertex.
New spares obtained after lifting a quotient are paid as singletons.
-/

namespace EGThirtySeven.Fold
open EGScale (PieceRule PieceBounds)
open EGReview Finset SimpleGraph
open PrefixSelection.Routing PrefixSelection.Routing.Growth
open scoped Classical

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {j n : ℕ}

theorem after_spares (he : Expands G (expansion j)) (E : SimpleGraph V)
    [DecidableRel E.Adj] (hdeg : ∀ v, ((E.neighborSet v).ncard : ℝ) ≤ expansion j / 4) :
    Expands (G \ E) (expansion j / 2) := by
  rw [show expansion j / 2 = expansion j - expansion j / 2 by ring]
  apply he.retain (E := E.edgeFinset)
  · intro u v huv
    by_cases h : E.Adj u v
    · exact .inr (mem_edgeFinset.mpr h)
    · exact .inl ((sdiff_adj _ _ _ _).mpr ⟨huv, h⟩)
  · intro v
    have heq : adjacentIn E.edgeFinset v = E.neighborFinset v := by
      ext w
      simp [mem_adjacentIn]
    rw [heq, E.card_neighborFinset_eq_degree]
    have h : (E.degree v : ℝ) ≤ expansion j / 4 := by
      simpa only [← Set.fintypeCard_eq_ncard, E.card_neighborSet_eq_degree] using hdeg v
    linarith only [h, expansion_pos j]

theorem reprice (he : Expands G (expansion j / 4))
    (hmin : expansion j ≤ size V) (hmax : size V ≤ order j)
    (piece : PieceRule.{u} n) (hcard : Fintype.card V ≤ n) :
    (partCost G : ℝ) ≤ 2.03 * size V := by
  have hb : PieceBounds (sample (j+7)) (expansion j / 4) (size V) :=
    quarter_piece j hmin hmax
  obtain ⟨E,hE,hcnt,_,m,hp,hprice⟩ := piece V hcard G he hb
  have hs := hp.sup (Parts.singletons E) disjoint_sdiff_self_left
  rw [sdiff_sup_cancel hE, edgeFinset_card, Set.fintypeCard_eq_ncard] at hs
  have hc := Nat.cast_le (α := ℝ) |>.mpr hs.cost_le
  rw [Nat.cast_add] at hc
  have hu : price (j+7) ≤ 1.03 := by
    unfold price
    rw [sample_tail]
    norm_num
  have hl := mul_le_mul_of_nonneg_right hu (show 0 ≤ size V by unfold size; positivity)
  unfold price at hl
  unfold size at *
  linarith only [hc, hprice, hl, Nat.cast_le (α := ℝ) |>.mpr hcnt]

theorem after_routes (he : Expands G (expansion j / 2))
    (hmin : expansion j ≤ size V) (hmax : size V ≤ order j)
    (piece : PieceRule.{u} n) (hcard : Fintype.card V ≤ n)
    (E : Finset (Sym2 V))
    (hE : ∀ v, 4 * (adjacentIn E v).card ≤ capacity j + 8 + 4 * endpoints j) :
    (partCost (G.deleteEdges E) : ℝ) ≤ 2.03 * size V := by
  apply reprice _ hmin hmax piece hcard
  rw [show expansion j / 4 = expansion j / 2 - expansion j / 4 by ring]
  apply he.retain (E := E)
  · intro x y hxy
    by_cases h : s(x, y) ∈ E
    · exact .inr h
    · exact .inl ⟨hxy, fun hx => h hx.1⟩
  · intro v
    have hw := width j
    have hh := capacity_min j
    have h : 2 * (adjacentIn E v).card ≤ capacity j := by have := hE v; omega
    have hl : 2 * ((adjacentIn E v).card : ℝ) ≤ capacity j := by exact_mod_cast h
    linarith only [hl, capacity_eq j]

end EGThirtySeven.Fold

end CyclePartitionProof
