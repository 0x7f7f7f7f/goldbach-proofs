import Mathlib

theorem Conjectures.MolsTen.TensorTrainContractionDoubleSumIdentity : ∀ (n k m : ℕ) (A : Fin n → Fin k → ℝ) (B : Fin k → Fin m → ℝ) (M : ℝ), (∀ i t, 0 ≤ A i t) → (∀ i t, A i t ≤ M) → (∀ t j, 0 ≤ B t j) → (∀ t j, B t j ≤ M) → ∑ i, ∑ j, ∑ t, A i t * B t j = ∑ t, (∑ i, A i t) * ∑ j, B t j ∧ ∑ i, ∑ j, ∑ t, A i t * B t j = ∑ j, ∑ i, ∑ t, A i t * B t j ∧ 0 ≤ ∑ i, ∑ j, ∑ t, A i t * B t j ∧ ∑ i, ∑ j, ∑ t, A i t * B t j ≤ n * m * k * M ^ 2 := by
  intro n k m A B M hA0 hAM hB0 hBM
  have hterm : ∀ i j, ∑ t, A i t * B t j ≤ k * M ^ 2 := by
    intro i j
    by_cases hk : k = 0
    · simp [hk]
    have hM : 0 ≤ M := le_trans (hA0 i ⟨0, Nat.pos_of_ne_zero hk⟩)
      (hAM i ⟨0, Nat.pos_of_ne_zero hk⟩)
    calc ∑ t, A i t * B t j ≤ ∑ _t : Fin k, M ^ 2 := by
          apply Finset.sum_le_sum
          intro t _
          calc A i t * B t j ≤ M * M :=
                mul_le_mul (hAM i t) (hBM t j) (hB0 t j) hM
            _ = M ^ 2 := by ring
      _ = k * M ^ 2 := by simp
  refine ⟨?_, Finset.sum_comm,
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      Finset.sum_nonneg (fun t _ => mul_nonneg (hA0 i t) (hB0 t j)))), ?_⟩
  · calc ∑ i, ∑ j, ∑ t, A i t * B t j
        = ∑ i, ∑ t, ∑ j, A i t * B t j :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ t, ∑ i, ∑ j, A i t * B t j := Finset.sum_comm
      _ = ∑ t, (∑ i, A i t) * ∑ j, B t j := by
          apply Finset.sum_congr rfl
          intro t _
          exact (Finset.sum_mul_sum _ _ _ _).symm
  · calc ∑ i, ∑ j, ∑ t, A i t * B t j
        ≤ ∑ _i : Fin n, ∑ _j : Fin m, k * M ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          exact Finset.sum_le_sum (fun j _ => hterm i j)
      _ = n * m * k * M ^ 2 := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
