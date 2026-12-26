import Mathlib

theorem Conjectures.MolsTen.PigouPriceOfAnarchyBound : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → (3 : ℝ) / 4 ≤ x ^ 2 + (1 - x) ∧ x ^ 2 + (1 - x) ≤ 1 ∧ (1 : ℝ) ^ 2 + (1 - 1) = 1 ∧ ((1 : ℝ) / 2) ^ 2 + (1 - 1 / 2) = 3 / 4 ∧ (1 : ℝ) / (3 / 4) = 4 / 3 := by
  intro x hx0 hx1
  refine ⟨by nlinarith [sq_nonneg (x - 1 / 2)], ?_, by norm_num,
    by norm_num, by norm_num⟩
  nlinarith [(mul_nonneg hx0 (sub_nonneg.mpr hx1))]
