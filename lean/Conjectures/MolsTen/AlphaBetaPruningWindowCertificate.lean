import Mathlib

theorem Conjectures.MolsTen.AlphaBetaPruningWindowCertificate : ∀ (n : ℕ) (x : Fin n → ℝ) (α β : ℝ), β ≤ α → (∀ i, β ≤ x i) → (∀ i, x i ≤ α) → (n : ℝ) * β ≤ ∑ i, x i ∧ ∑ i, x i ≤ (n : ℝ) * α := by
  intro n x α β hβα hβ hα
  constructor
  · calc (n : ℝ) * β = ∑ _i : Fin n, β := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ ∑ i, x i := Finset.sum_le_sum fun i _ => hβ i
  · calc ∑ i, x i ≤ ∑ _i : Fin n, α :=
          Finset.sum_le_sum fun i _ => hα i
      _ = (n : ℝ) * α := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
