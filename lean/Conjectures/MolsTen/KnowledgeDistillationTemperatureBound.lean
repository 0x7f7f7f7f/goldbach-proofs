import Mathlib

theorem Conjectures.MolsTen.KnowledgeDistillationTemperatureBound : ∀ (a b T : ℝ), 0 < T → 0 < Real.exp (a / T) / (Real.exp (a / T) + Real.exp (b / T)) ∧ Real.exp (a / T) / (Real.exp (a / T) + Real.exp (b / T)) + Real.exp (b / T) / (Real.exp (a / T) + Real.exp (b / T)) = 1 ∧ (a ≤ b → Real.exp (a / T) / (Real.exp (a / T) + Real.exp (b / T)) ≤ 1 / 2) := by
  intro a b T hT
  have hea : (0 : ℝ) < Real.exp (a / T) := Real.exp_pos _
  have heb : (0 : ℝ) < Real.exp (b / T) := Real.exp_pos _
  have hden : (0 : ℝ) < Real.exp (a / T) + Real.exp (b / T) := by linarith
  refine ⟨by positivity, by
    have hne : Real.exp (a / T) + Real.exp (b / T) ≠ 0 := ne_of_gt hden
    field_simp <;> ring, fun hab => ?_⟩
  rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
  have h := Real.exp_le_exp.mpr (show a / T ≤ b / T by
    rw [div_le_div_iff₀ hT hT]
    nlinarith [hab, hT])
  nlinarith [h, hea, heb]
