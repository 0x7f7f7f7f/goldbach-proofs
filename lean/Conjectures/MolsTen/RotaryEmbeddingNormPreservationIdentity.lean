import Mathlib

theorem Conjectures.MolsTen.RotaryEmbeddingNormPreservationIdentity : ∀ (x y u v c s : ℝ), c ^ 2 + s ^ 2 = 1 → (c * x - s * y) ^ 2 + (s * x + c * y) ^ 2 = x ^ 2 + y ^ 2 ∧ (c * x - s * y) * (c * u - s * v) + (s * x + c * y) * (s * u + c * v) = x * u + y * v := by
  intro x y u v c s h
  refine ⟨by linear_combination (x ^ 2 + y ^ 2) * h,
    by linear_combination (x * u + y * v) * h⟩
