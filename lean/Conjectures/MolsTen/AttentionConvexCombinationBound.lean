import Mathlib

theorem Conjectures.MolsTen.AttentionConvexCombinationBound : ∀ (n : ℕ) (w x : Fin n → ℝ) (m M : ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → (∀ i, m ≤ x i) → (∀ i, x i ≤ M) → m ≤ ∑ i, w i * x i ∧ ∑ i, w i * x i ≤ M ∧ ∑ i, w i * (x i - m) = ∑ i, w i * x i - m ∧ ∑ i, w i * (M - x i) = M - ∑ i, w i * x i := by
  intro n w x m M hw hsum hxm hxM
  have hwm : ∑ i, w i * m = m := by
    rw [← Finset.sum_mul, hsum, one_mul]
  have hwM : ∑ i, w i * M = M := by
    rw [← Finset.sum_mul, hsum, one_mul]
  have hlow : ∑ i, w i * m ≤ ∑ i, w i * x i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hxm i) (hw i)
  have hhigh : ∑ i, w i * x i ≤ ∑ i, w i * M :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hxM i) (hw i)
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · calc ∑ i, w i * (x i - m) = ∑ i, (w i * x i - w i * m) :=
        Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, w i * x i - m := by
          rw [Finset.sum_sub_distrib, hwm]
  · calc ∑ i, w i * (M - x i) = ∑ i, (w i * M - w i * x i) :=
        Finset.sum_congr rfl fun i _ => by ring
      _ = M - ∑ i, w i * x i := by
          rw [Finset.sum_sub_distrib, hwM]
