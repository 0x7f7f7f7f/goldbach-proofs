import Conjectures.PaperProblems.CycleEdgeBudget.EGThirtySeven.Plan
import Conjectures.PaperProblems.CycleEdgeBudget.EGPiece.Close

namespace CyclePartitionProof

/-! Reverse the charges from a genuine graph hierarchy, padding shorter
runs by zero, and use the seven-term weighted estimate. -/

namespace EGThirtySeven
open Finset SimpleGraph
open EGScale (Run Scale)
open EGReview (partCost cost_parts Parts)

private theorem price_tail (j : ℕ) : price (7+j) ≤ 1.03 := by
  rw [Nat.add_comm, price, sample_tail]
  norm_num

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {s : ℕ → Scale V} {m : ℕ} {G : SimpleGraph V} {r : Run V}

/-- The folded partition is allowed to replace the earlier piece payment. -/
def Folding (r : Run V) (G : SimpleGraph V) (s : ℕ → Scale V) (m : ℕ) : Prop :=
  ∀ i : ℕ, i + 7 < m → ∃ k : ℕ, Parts G k ∧
    (k : ℝ) ≤ 37 * Fintype.card V - 32.5 * r.mass i + r.spent s (i + 8) +
      1.5 * (1 / 2) ^ (m - (i + 8)) * Fintype.card V

theorem conclude (hr : r.Valid G s m) (hs : Plan s m)
    (hf : Folding r G s m) : Parts G (37 * Fintype.card V) := by
  let A (j : ℕ) := r.spent s (m - j)
  let u (j : ℕ) := if j < m then price j * r.mass (m - (j + 1)) else 0
  have hn : 0 ≤ (Fintype.card V : ℝ) := by positivity
  have hA (j : ℕ) (_ : j < 7 + (m - 7)) : 0 ≤ A j := by
    apply Finset.sum_nonneg
    intro i hi
    have hi' := mem_range.mp hi
    rw [hs.paid i (by omega)]
    exact mul_nonneg (price_pos _).le (by unfold Run.mass; positivity)
  have hstep (j : ℕ) (_ : j < 7 + (m - 7)) : A j = u j + A (j + 1) := by
    unfold A u
    split
    · rw [show m - j = m - (j + 1) + 1 by omega, Run.spent, sum_range_succ,
        hs.paid _ (by omega), show m - (m - (j + 1) + 1) = j by omega, add_comm]
      rfl
    · rw [show m - j = 0 by omega, show m - (j + 1) = 0 by omega, zero_add]
  have hlast : A (7 + (m - 7)) = 0 := by
    unfold A
    rw [show m - (7 + (m - 7)) = 0 by omega]
    simp [Run.spent]
  have hcap (j : ℕ) (_ : j < 7) : u j ≤ price j * ((1 + 0.016 * (1/2)^j) * Fintype.card V) := by
    unfold u
    split
    · exact mul_le_mul_of_nonneg_left (mass_cap hr hs j (by omega)) (price_pos j).le
    · exact mul_nonneg (price_pos j).le (by positivity)
  have hgap (j : ℕ) (hj : j < m - 7) :
      (partCost G : ℝ) ≤ 37 * Fintype.card V - (32.5 / 1.03) * u (7 + j) + A j +
        1.5 * (1 / 2) ^ j * Fintype.card V := by
    let i := m - (7 + j + 1)
    obtain ⟨k, hk, hbound⟩ := hf i (by unfold i; omega)
    rw [show m - (i + 8) = j by unfold i; omega,
      show i + 8 = m - j by unfold i; omega] at hbound
    rw [show u (7 + j) = price (7+j) * r.mass i by unfold u; rw [ite_eq_left (by omega)]]
    have h0 : 0 ≤ r.mass i := by unfold Run.mass; positivity
    refine (Nat.cast_le.mpr hk.cost_le).trans (hbound.trans ?_)
    unfold A
    linarith only [h0, mul_le_mul_of_nonneg_right (price_tail j) h0]
  have h := close (m - 7) (Fintype.card V) (partCost G) A u hn
    hA hstep hlast hcap (finish hr hs) hgap
  exact (cost_parts G).mono (by exact_mod_cast h)

end EGThirtySeven

end CyclePartitionProof
