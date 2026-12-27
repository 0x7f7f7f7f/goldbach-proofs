import Mathlib

theorem Conjectures.MolsTen.ImportanceSamplingSelfNormalizedBound : (∀ (n : ℕ) (w f : Fin n → ℝ) (lo hi c : ℝ), (∀ i, 0 ≤ w i) → 0 < ∑ i, w i → (∀ i, lo ≤ f i) → (∀ i, f i ≤ hi) → ∑ i, w i / (∑ j, w j) = 1 ∧ lo ≤ (∑ i, w i * f i) / (∑ j, w j) ∧ (∑ i, w i * f i) / (∑ j, w j) ≤ hi ∧ (∑ i, w i * (f i - c)) / (∑ j, w j) = (∑ i, w i * f i) / (∑ j, w j) - c ∧ ∑ i, ∑ j, (w i / (∑ t, w t)) * (w j / (∑ t, w t)) = 1) := by
  intro n w f lo hi c hw ht hl hu
  have hs : ∑ i, w i / (∑ j, w j) = 1 := by
    rw [← Finset.sum_div, div_self ht.ne']
  refine ⟨hs, (le_div_iff₀ ht).mpr ?_, (div_le_iff₀ ht).mpr ?_, ?_, ?_⟩
  · rw [mul_comm, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hl i) (hw i)
  · rw [mul_comm, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu i) (hw i)
  · simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sub_div, mul_comm _ c,
      mul_div_cancel_right₀ _ ht.ne']
  · simp_rw [← Finset.mul_sum, hs, mul_one]
    exact hs
