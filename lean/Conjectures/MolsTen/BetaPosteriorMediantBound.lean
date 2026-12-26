import Mathlib

theorem Conjectures.MolsTen.BetaPosteriorMediantBound : ∀ (a b c d : ℝ), 0 ≤ a → 0 ≤ c → 0 < b → 0 < d → a / b ≤ c / d → a / b ≤ (a + c) / (b + d) ∧ (a + c) / (b + d) ≤ c / d ∧ 0 ≤ (a + c) / (b + d) := by
  intro a b c d ha hc hb hd h
  have hcross : a * d ≤ c * b := by
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hd)
    rw [div_mul_cancel₀ _ (ne_of_gt hd)] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hb)
    have heq : (a / b * d) * b = a * d := by
      field_simp <;> ring
    rw [heq] at h2
    exact h2
  refine ⟨?_, ?_, div_nonneg (by linarith) (by linarith)⟩
  · refine (div_le_iff₀ hb).mpr ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : (0 : ℝ) < b + d)]
    linarith
  · refine (div_le_iff₀ (by linarith : (0 : ℝ) < b + d)).mpr ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    linarith
