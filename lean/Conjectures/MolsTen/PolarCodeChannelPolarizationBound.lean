import Mathlib

theorem Conjectures.MolsTen.PolarCodeChannelPolarizationBound : ∀ (z : ℝ), 0 ≤ z → z ≤ 1 → 0 ≤ z ^ 2 ∧ z ^ 2 ≤ 1 ∧ 0 ≤ 2 * z - z ^ 2 ∧ 2 * z - z ^ 2 ≤ 1 ∧ z ^ 2 + (2 * z - z ^ 2) = 2 * z ∧ z ^ 2 ≤ z ∧ z ≤ 2 * z - z ^ 2 := by
  intro z h0 h1
  have hprod : 0 ≤ z * (1 - z) := mul_nonneg h0 (by linarith)
  refine ⟨by positivity, pow_le_one₀ h0 h1, by nlinarith,
    by nlinarith [sq_nonneg (z - 1)], by ring, by nlinarith,
    by nlinarith⟩
