import Mathlib

theorem Conjectures.MolsTen.ExponentiatedGradientNormalizationIdentity : ∀ (η a b : ℝ), 0 < Real.exp (-η * a) / (Real.exp (-η * a) + Real.exp (-η * b)) ∧ Real.exp (-η * a) / (Real.exp (-η * a) + Real.exp (-η * b)) + Real.exp (-η * b) / (Real.exp (-η * a) + Real.exp (-η * b)) = 1 ∧ (Real.exp (-η * a) / (Real.exp (-η * a) + Real.exp (-η * b))) * Real.exp (-η * b) = (Real.exp (-η * b) / (Real.exp (-η * a) + Real.exp (-η * b))) * Real.exp (-η * a) := by
  intro η a b
  have hpos : 0 < Real.exp (-η * a) + Real.exp (-η * b) := by positivity
  refine ⟨by positivity, ?_, ?_⟩
  · have hne : Real.exp (-η * a) + Real.exp (-η * b) ≠ 0 := ne_of_gt hpos
    field_simp
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    congr 1
    ring
