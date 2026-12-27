import Mathlib

theorem Conjectures.MolsTen.RopeRotationNormIdentity : ∀ (x y c s : ℝ), c ^ 2 + s ^ 2 = 1 → (x * c - y * s) ^ 2 + (x * s + y * c) ^ 2 = x ^ 2 + y ^ 2 ∧ (x * c - y * s) * c + (x * s + y * c) * s = x ∧ (x * s + y * c) * c - (x * c - y * s) * s = y := by
  intro x y c s h
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (x ^ 2 + y ^ 2) * h
  · linear_combination x * h
  · linear_combination y * h
