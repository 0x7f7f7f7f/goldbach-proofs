import Mathlib

theorem Conjectures.MolsTen.GromovWassersteinDoubleSumBound : ∀ (n : ℕ) (w : Fin n → ℝ) (D : Fin n → Fin n → ℝ) (M : ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → (∀ i j, 0 ≤ D i j) → (∀ i j, D i j ≤ M) → 0 ≤ ∑ i, ∑ j, w i * w j * D i j ∧ ∑ i, ∑ j, w i * w j * D i j ≤ M ∧ ∑ i, ∑ j, w i * w j * D i j = ∑ j, ∑ i, w i * w j * D i j ∧ ((∀ i j, D i j = D j i) → ∑ i, ∑ j, w i * w j * D i j = ∑ i, ∑ j, w i * w j * D j i) := by
  intro n w D M hw0 hw hD0 hDM
  have hbound : ∑ i, ∑ j, w i * w j * D i j ≤ M := by
    calc ∑ i, ∑ j, w i * w j * D i j
        ≤ ∑ i, ∑ j, w i * w j * M := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_left (hDM i j)
            (mul_nonneg (hw0 i) (hw0 j))
      _ = M := by
          have hinner : ∀ i : Fin n, ∑ j, w i * w j * M = w i * M := by
            intro i
            calc ∑ j, w i * w j * M = (w i * M) * ∑ j, w j := by
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro j _
                  ring
              _ = w i * M := by rw [hw, mul_one]
          rw [Finset.sum_congr rfl (fun i _ => hinner i),
            ← Finset.sum_mul, hw, one_mul]
  refine ⟨Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (mul_nonneg (hw0 i) (hw0 j)) (hD0 i j))),
    hbound, Finset.sum_comm, ?_⟩
  intro hsym
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hsym i j]
