import Mathlib

theorem Conjectures.MolsTen.OkapiSaturationMonotonicityBound : ∀ (k t1 t2 : ℝ), 0 < k → 0 ≤ t1 → t1 ≤ t2 → t1 * (k + 1) / (t1 + k) ≤ t2 * (k + 1) / (t2 + k) ∧ t2 * (k + 1) / (t2 + k) ≤ k + 1 ∧ 0 ≤ t1 * (k + 1) / (t1 + k) := by
  intro k t1 t2 hk ht1 ht12
  have hd1 : (0 : ℝ) < t1 + k := by linarith
  have hd2 : (0 : ℝ) < t2 + k :=
    by linarith
  refine ⟨(div_le_iff₀ hd1).mpr ?_,
    (div_le_iff₀ hd2).mpr (by nlinarith [mul_pos hk hk,
      (mul_nonneg (le_of_lt hk) (le_trans ht1 ht12))]),
    div_nonneg (mul_nonneg ht1 (by linarith)) (le_of_lt hd1)⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hd2]
  nlinarith [(mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ k + 1 by linarith)
    (le_of_lt hk)) (sub_nonneg.mpr ht12))]
