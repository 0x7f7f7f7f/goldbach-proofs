import Mathlib

theorem Conjectures.MolsTen.MixedPrecisionLossScalingIdentity : ∀ (s g M : ℝ) (k : ℕ), 0 < s → (s * g) / s = g ∧ s * (g / s) = g ∧ (g ≤ M / s → s * g ≤ M) ∧ ((2 : ℝ) ^ k * g) / (2 : ℝ) ^ k = g := by
  intro s g M k hs
  refine ⟨mul_div_cancel_left₀ g (ne_of_gt hs),
    mul_div_cancel₀ g (ne_of_gt hs), fun hg => ?_,
    mul_div_cancel_left₀ g (by positivity)⟩
  rw [le_div_iff₀ hs] at hg
  rw [mul_comm s g]
  exact hg
