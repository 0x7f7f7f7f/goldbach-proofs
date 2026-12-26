import Mathlib

theorem Conjectures.MolsTen.BordaScoreCountingIdentity : ∀ (n : ℕ) (a : Fin n → ℝ), (∀ i, 0 ≤ a i) → (∀ i, a i ≤ (n : ℝ) - 1) → ∑ i, a i + ∑ i, ((n : ℝ) - 1 - a i) = (n : ℝ) * ((n : ℝ) - 1) ∧ 0 ≤ ∑ i, a i ∧ ∑ i, a i ≤ (n : ℝ) * ((n : ℝ) - 1) := by
  intro n a ha0 ha1
  have hcomp : ∑ i, ((n : ℝ) - 1 - a i)
      = (n : ℝ) * ((n : ℝ) - 1) - ∑ i, a i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hnn : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => ha0 i
  have hle : ∑ i, a i ≤ (n : ℝ) * ((n : ℝ) - 1) := by
    calc ∑ i, a i ≤ ∑ _i : Fin n, ((n : ℝ) - 1) :=
          Finset.sum_le_sum fun i _ => ha1 i
      _ = (n : ℝ) * ((n : ℝ) - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  exact ⟨by linarith [hcomp], hnn, hle⟩
