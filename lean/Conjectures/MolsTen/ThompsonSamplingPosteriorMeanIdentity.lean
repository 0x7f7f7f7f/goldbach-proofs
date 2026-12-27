import Mathlib

theorem Conjectures.MolsTen.ThompsonSamplingPosteriorMeanIdentity : ∀ (α β s f : ℝ), 0 < α → 0 < β → 0 ≤ s → 0 ≤ f → 0 < (α + s) / (α + β + s + f) ∧ (α + s) / (α + β + s + f) < 1 ∧ 1 - (α + s) / (α + β + s + f) = (β + f) / (α + β + s + f) ∧ (α + s) / (α + β + s + f) ≤ (α + s + 1) / (α + β + s + f + 1) := by
  intro α β s f hα hβ hs hf
  have hden : (0 : ℝ) < α + β + s + f := by linarith
  refine ⟨by positivity, by
    rw [div_lt_one hden]; linarith, by field_simp; ring, ?_⟩
  rw [div_le_div_iff₀ hden (by linarith)]
  nlinarith [mul_pos hβ (show (0 : ℝ) < 1 by norm_num), hf, hα, hs]
