import Mathlib

theorem Conjectures.MolsTen.RotaryPositionEmbeddingNormIdentity : ∀ (a b θ : ℝ), (a * Real.cos θ - b * Real.sin θ) ^ 2 + (a * Real.sin θ + b * Real.cos θ) ^ 2 = a ^ 2 + b ^ 2 ∧ (a * Real.cos θ - b * Real.sin θ) * Real.cos θ + (a * Real.sin θ + b * Real.cos θ) * Real.sin θ = a ∧ (-(a * Real.cos θ - b * Real.sin θ)) * Real.sin θ + (a * Real.sin θ + b * Real.cos θ) * Real.cos θ = b := by
  intro a b θ
  have h := Real.cos_sq_add_sin_sq θ
  refine ⟨by linear_combination (a ^ 2 + b ^ 2) * h,
    by linear_combination a * h, by linear_combination b * h⟩
