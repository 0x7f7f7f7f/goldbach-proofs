import Mathlib

theorem Conjectures.MolsTen.HashingAmplificationIdentity : ∀ (p q : ℝ), 0 ≤ p → p ≤ q → q ≤ 1 → p ^ 2 ≤ p ∧ p ≤ 2 * p - p ^ 2 ∧ 2 * p - p ^ 2 ≤ 2 * q - q ^ 2 ∧ (2 * p - p ^ 2) + (1 - p) ^ 2 = 1 := by
  intro p q hp hpq hq
  have hp1 : p ≤ 1 := le_trans hpq hq
  refine ⟨by nlinarith [mul_nonneg hp (sub_nonneg.mpr hp1)],
    by nlinarith [mul_nonneg hp (sub_nonneg.mpr hp1)],
    by nlinarith [(mul_nonneg (sub_nonneg.mpr hpq)
      (show (0 : ℝ) ≤ 2 - p - q by linarith))],
    by ring⟩
