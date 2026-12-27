import Mathlib

theorem Conjectures.MolsTen.FlowMatchingInterpolationIdentity : ∀ (x0 x1 t : ℝ), 0 ≤ t → t ≤ 1 → (1 - 0) * x0 + 0 * x1 = x0 ∧ (1 - 1) * x0 + 1 * x1 = x1 ∧ ((1 - t) * x0 + t * x1) - x0 = t * (x1 - x0) ∧ x1 - ((1 - t) * x0 + t * x1) = (1 - t) * (x1 - x0) ∧ (x0 ≤ x1 → x0 ≤ (1 - t) * x0 + t * x1 ∧ (1 - t) * x0 + t * x1 ≤ x1) := by
  intro x0 x1 t ht0 ht1
  refine ⟨by ring, by ring, by ring, by ring, fun h => ⟨?_, ?_⟩⟩
  · nlinarith [mul_nonneg ht0 (show (0 : ℝ) ≤ x1 - x0 by linarith)]
  · nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - t by linarith)
      (show (0 : ℝ) ≤ x1 - x0 by linarith)]
