import Mathlib

theorem Conjectures.MolsTen.MedusaDraftTreeCountingBound : (∀ (b : ℝ) (d : ℕ), 1 < b → ∑ i ∈ Finset.range d, b ^ i = (b ^ d - 1) / (b - 1) ∧ b ^ d ≤ ∑ i ∈ Finset.range (d + 1), b ^ i ∧ ∑ i ∈ Finset.range d, b ^ i ≤ b ^ d / (b - 1)) := by
  intro b d hb
  have hp : 0 < b := by linarith
  have e := geom_sum_eq (show b ≠ 1 by linarith) d
  refine ⟨e, ?_, ?_⟩
  · rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => (pow_nonneg hp.le i))
  · rw [e]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
