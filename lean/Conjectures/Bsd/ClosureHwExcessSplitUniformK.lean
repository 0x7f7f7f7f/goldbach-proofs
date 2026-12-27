import Mathlib
import Conjectures.Bsd.ClosureHwTwoColorUniformK

theorem Conjectures.Bsd.ClosureHwExcessSplitUniformK : (∀ (r1 r2 cover charge debit N cost error C1 C2 : ℝ), 0 ≤ cost → 0 ≤ error * cover → r1 - cover ≤ charge * (1 + 30 / N) - debit + (C1 * cost + C2 * (error * cover)) → r2 - cover ≤ charge * (1 + 30 / N) - debit + (C1 * cost + C2 * (error * cover)) → ∃ K : ℝ, 1 ≤ K ∧ K ≤ max 1 (max C1 C2) ∧ C1 * cost + C2 * (error * cover) ≤ K * (cost + error * cover) ∧ r1 - cover ≤ charge * (1 + 30 / N) - debit + K * (cost + error * cover) ∧ r2 - cover ≤ charge * (1 + 30 / N) - debit + K * (cost + error * cover) ∧ ∀ K' : ℝ, K ≤ K' → r1 - cover ≤ charge * (1 + 30 / N) - debit + K' * (cost + error * cover) ∧ r2 - cover ≤ charge * (1 + 30 / N) - debit + K' * (cost + error * cover)) := by
  intro r1 r2 cover charge debit N cost error C1 C2 hc he h1 h2
  let K := max 1 (max C1 C2)
  have a : C1 ≤ K := (le_max_left C1 C2).trans (le_max_right _ _)
  have b : C2 ≤ K := (le_max_right C1 C2).trans (le_max_right _ _)
  have h : C1 * cost + C2 * (error * cover) ≤ K * (cost + error * cover) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right a hc) (mul_le_mul_of_nonneg_right b he)
  refine ⟨K,le_max_left _ _,le_rfl,h,h1.trans (add_le_add le_rfl h),h2.trans (add_le_add le_rfl h),?_⟩
  intro k hk
  have t := h.trans (mul_le_mul_of_nonneg_right hk (add_nonneg hc he))
  exact ⟨h1.trans (add_le_add le_rfl t),h2.trans (add_le_add le_rfl t)⟩
