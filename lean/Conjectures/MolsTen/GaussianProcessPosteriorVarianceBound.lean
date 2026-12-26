import Mathlib

theorem Conjectures.MolsTen.GaussianProcessPosteriorVarianceBound : ∀ (v k s : ℝ), 0 ≤ v → 0 < s → k ^ 2 ≤ v * s → 0 ≤ v - k ^ 2 / s ∧ v - k ^ 2 / s ≤ v ∧ (v - k ^ 2 / s) * s = v * s - k ^ 2 := by
  intro v k s hv hs hk
  have hle : k ^ 2 / s ≤ v := (div_le_iff₀ hs).mpr hk
  refine ⟨by linarith,
    by have := div_nonneg (sq_nonneg k) (le_of_lt hs); linarith, ?_⟩
  rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hs)]
