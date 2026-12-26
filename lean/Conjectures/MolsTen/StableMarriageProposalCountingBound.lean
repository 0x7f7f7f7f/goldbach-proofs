import Mathlib

theorem Conjectures.MolsTen.StableMarriageProposalCountingBound : ∀ (n : ℕ) (p : Fin n → ℝ), (∀ i, 1 ≤ p i) → (∀ i, p i ≤ (n : ℝ)) → (n : ℝ) ≤ ∑ i, p i ∧ ∑ i, p i ≤ (n : ℝ) ^ 2 ∧ ∑ i, (p i - 1) = ∑ i, p i - (n : ℝ) ∧ ∑ i, ((n : ℝ) - p i) = (n : ℝ) ^ 2 - ∑ i, p i := by
  intro n p hp1 hpn
  have hlow : (n : ℝ) ≤ ∑ i, p i := by
    calc (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
      _ ≤ ∑ i, p i := Finset.sum_le_sum fun i _ => hp1 i
  have hhigh : ∑ i, p i ≤ (n : ℝ) ^ 2 := by
    calc ∑ i, p i ≤ ∑ _i : Fin n, (n : ℝ) :=
          Finset.sum_le_sum fun i _ => hpn i
      _ = (n : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
  refine ⟨hlow, hhigh, ?_, ?_⟩
  · rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  · rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
