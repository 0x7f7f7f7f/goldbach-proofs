import Mathlib

theorem Conjectures.MolsTen.CosineLearningRateScheduleBound : ∀ (lo hi θ : ℝ), lo ≤ hi → lo ≤ lo + (hi - lo) * (1 + Real.cos θ) / 2 ∧ lo + (hi - lo) * (1 + Real.cos θ) / 2 ≤ hi ∧ lo + (hi - lo) * (1 + Real.cos 0) / 2 = hi ∧ lo + (hi - lo) * (1 + Real.cos Real.pi) / 2 = lo := by
  intro lo hi θ hlohi
  have hcos1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hcos0 : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hdiff : (0 : ℝ) ≤ hi - lo := by linarith
  refine ⟨by nlinarith [mul_nonneg hdiff (show (0 : ℝ) ≤ 1 + Real.cos θ by linarith)],
    by nlinarith [mul_le_mul_of_nonneg_left hcos1 hdiff], by rw [Real.cos_zero]; ring, by rw [Real.cos_pi]; ring⟩
