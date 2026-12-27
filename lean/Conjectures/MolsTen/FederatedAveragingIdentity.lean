import Mathlib

theorem Conjectures.MolsTen.FederatedAveragingIdentity : ∀ (n : ℕ) (w x : Fin n → ℝ) (m M : ℝ), (∀ i, 0 ≤ w i) → 0 < ∑ i, w i → (∀ i, m ≤ x i) → (∀ i, x i ≤ M) → (∑ i, w i) * ((∑ i, w i * x i) / ∑ i, w i) = ∑ i, w i * x i ∧ m ≤ (∑ i, w i * x i) / ∑ i, w i ∧ (∑ i, w i * x i) / ∑ i, w i ≤ M := by
  intro n w x m M hw hW hxm hxM
  have hW' : (∑ i, w i) ≠ 0 := ne_of_gt hW
  have hlow : m * ∑ i, w i ≤ ∑ i, w i * x i := by
    calc m * ∑ i, w i = ∑ i, w i * m := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i, w i * x i :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hxm i) (hw i)
  have hhigh : ∑ i, w i * x i ≤ M * ∑ i, w i := by
    calc ∑ i, w i * x i ≤ ∑ i, w i * M :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hxM i) (hw i)
      _ = M * ∑ i, w i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨mul_div_cancel₀ _ hW', ?_, ?_⟩
  · rw [le_div_iff₀ hW]
    linarith [hlow]
  · rw [div_le_iff₀ hW]
    linarith [hhigh]
