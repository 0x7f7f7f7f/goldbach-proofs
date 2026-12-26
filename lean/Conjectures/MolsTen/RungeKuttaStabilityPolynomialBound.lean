import Mathlib

theorem Conjectures.MolsTen.RungeKuttaStabilityPolynomialBound : ∀ z : ℝ, 0 ≤ z → z ≤ 2 → 0 ≤ 1 - z + z ^ 2 / 2 - z ^ 3 / 6 + z ^ 4 / 24 ∧ 1 - z + z ^ 2 / 2 - z ^ 3 / 6 + z ^ 4 / 24 ≤ 1 := by
  intro z hz0 hz2
  have hquad : (0 : ℝ) ≤ z ^ 2 - 2 * z + 8 := by
    nlinarith [sq_nonneg (z - 1)]
  constructor
  · nlinarith [sq_nonneg (z ^ 2 - 2 * z), sq_nonneg (z - 1)]
  · nlinarith [(mul_nonneg hz0
      (mul_nonneg (sub_nonneg.mpr hz2) hquad))]
