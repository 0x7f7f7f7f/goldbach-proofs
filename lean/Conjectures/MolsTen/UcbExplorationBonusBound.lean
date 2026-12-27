import Mathlib

theorem Conjectures.MolsTen.UcbExplorationBonusBound : ∀ (t n m : ℝ), 1 ≤ t → 0 < n → n ≤ m → 0 ≤ Real.sqrt (2 * Real.log t / m) ∧ Real.sqrt (2 * Real.log t / m) ≤ Real.sqrt (2 * Real.log t / n) ∧ (Real.sqrt (2 * Real.log t / n)) ^ 2 = 2 * Real.log t / n ∧ 0 ≤ Real.log t := by
  intro t n m ht hn hnm
  have hlog : 0 ≤ Real.log t := Real.log_nonneg ht
  have hfrac : 2 * Real.log t / m ≤ 2 * Real.log t / n := by
    apply div_le_div_of_nonneg_left (by linarith) hn hnm
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt hfrac, ?_, hlog⟩
  rw [Real.sq_sqrt (by positivity)]
