import Mathlib

theorem Conjectures.MolsTen.NegativeSamplingObjectiveBound : ∀ (a b : ℝ), 0 ≤ b → 0 < 1 / (1 + Real.exp a) ∧ 1 / (1 + Real.exp a) < 1 ∧ 1 / (1 + Real.exp a) + Real.exp a / (1 + Real.exp a) = 1 ∧ 1 / (1 + Real.exp (a + b)) ≤ 1 / (1 + Real.exp a) := by
  intro a b hb
  have he : (0 : ℝ) < Real.exp a := Real.exp_pos a
  have hden : (0 : ℝ) < 1 + Real.exp a := by linarith
  refine ⟨by positivity, by rw [div_lt_one hden]; linarith, by
    have hne : (1 : ℝ) + Real.exp a ≠ 0 := ne_of_gt hden
    field_simp <;> ring, ?_⟩
  apply one_div_le_one_div_of_le hden
  have h := Real.exp_le_exp.mpr (show a ≤ a + b by linarith)
  linarith
