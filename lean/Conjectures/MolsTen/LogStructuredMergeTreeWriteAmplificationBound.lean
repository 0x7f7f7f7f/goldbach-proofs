import Mathlib

theorem Conjectures.MolsTen.LogStructuredMergeTreeWriteAmplificationBound : ∀ (n : ℕ) (s : Fin n → ℝ) (B T : ℝ), 0 ≤ B → 1 ≤ T → (∀ i, s i ≤ B * T ^ i.val) → ∑ i, s i ≤ B * ∑ i : Fin n, T ^ i.val ∧ ∑ i : Fin n, T ^ i.val ≤ (n : ℝ) * T ^ n ∧ ∑ i, s i ≤ B * ((n : ℝ) * T ^ n) := by
  intro n s B T hB hT hs
  have hfirst : ∑ i, s i ≤ B * ∑ i : Fin n, T ^ i.val := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hs i
  have hsecond : ∑ i : Fin n, T ^ i.val ≤ (n : ℝ) * T ^ n := by
    calc ∑ i : Fin n, T ^ i.val ≤ ∑ _i : Fin n, T ^ n := by
          apply Finset.sum_le_sum
          intro i _
          exact pow_le_pow_right₀ hT (le_of_lt i.isLt)
      _ = (n : ℝ) * T ^ n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  refine ⟨hfirst, hsecond, le_trans hfirst ?_⟩
  exact mul_le_mul_of_nonneg_left hsecond hB
