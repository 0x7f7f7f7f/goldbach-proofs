import Mathlib

theorem Conjectures.MolsTen.MetaAnalysisInverseVarianceBound : ∀ (n : ℕ) (w y : Fin n → ℝ) (m M : ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → (∀ i, m ≤ y i) → (∀ i, y i ≤ M) → m ≤ ∑ i, w i * y i ∧ ∑ i, w i * y i ≤ M ∧ ∑ i, w i * (y i - m) = (∑ i, w i * y i) - m := by
  intro n w y m M hw0 hw hym hyM
  refine ⟨?_, ?_, ?_⟩
  · calc m = ∑ i, w i * m := by
          rw [← Finset.sum_mul, hw, one_mul]
      _ ≤ ∑ i, w i * y i :=
          Finset.sum_le_sum (fun i _ =>
            mul_le_mul_of_nonneg_left (hym i) (hw0 i))
  · calc ∑ i, w i * y i ≤ ∑ i, w i * M :=
          Finset.sum_le_sum (fun i _ =>
            mul_le_mul_of_nonneg_left (hyM i) (hw0 i))
      _ = M := by rw [← Finset.sum_mul, hw, one_mul]
  · calc ∑ i, w i * (y i - m) = ∑ i, (w i * y i - w i * m) :=
          Finset.sum_congr rfl (fun i _ => by ring)
      _ = (∑ i, w i * y i) - m := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
