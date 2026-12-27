import Mathlib

theorem Conjectures.MolsTen.HorvitzThompsonEstimatorIdentity : (∀ (n : ℕ) (y pi : Fin n → ℝ), (∀ i, 0 < pi i) → (∀ i, pi i ≤ 1) → ∑ i, pi i * (y i / pi i) = ∑ i, y i ∧ ∑ i, y i ^ 2 ≤ ∑ i, pi i * (y i / pi i) ^ 2 ∧ ∑ i, pi i * ((y i / pi i) - y i) = (∑ i, y i) - ∑ i, pi i * y i ∧ (∀ i, y i ^ 2 ≤ pi i * (y i / pi i) ^ 2) ∧ ∑ i, (1 - pi i) * (y i / pi i) = (∑ i, y i / pi i) - ∑ i, y i) := by
  intro n y pi hp hu
  have cancel (i : Fin n) : pi i * (y i / pi i) = y i := by
    rw [mul_comm, div_mul_cancel₀ _ (hp i).ne']
  have bound (i : Fin n) : y i ^ 2 ≤ pi i * (y i / pi i) ^ 2 := by
    have pp : pi i ^ 2 ≤ pi i := by
      rw [sq]
      exact mul_le_of_le_one_right (hp i).le (hu i)
    have h := mul_le_mul_of_nonneg_right pp (sq_nonneg (y i / pi i))
    rw [← mul_pow, cancel] at h
    exact h
  refine ⟨?_, Finset.sum_le_sum (fun i _ => bound i), ?_, bound, ?_⟩
  · simp only [cancel]
  · simp only [mul_sub, cancel, Finset.sum_sub_distrib]
  · simp only [sub_mul, one_mul, cancel, Finset.sum_sub_distrib]
