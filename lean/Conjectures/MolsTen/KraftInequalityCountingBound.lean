import Mathlib

theorem Conjectures.MolsTen.KraftInequalityCountingBound : (∀ (n D : ℕ) (d : Fin n → ℕ), (∀ i, d i ≤ D) → ∑ i, (1 / 2 : ℝ) ^ (d i) ≤ 1 → ∑ i, (2 : ℝ) ^ (D - d i) ≤ 2 ^ D ∧ (∀ i, (1 / 2 : ℝ) ^ (d i) ≤ 1) ∧ (2 : ℝ) ^ D * ∑ i, (1 / 2 : ℝ) ^ (d i) = ∑ i, (2 : ℝ) ^ (D - d i)) := by
  intro n D d hd hk
  have e : (2 : ℝ) ^ D * ∑ i, (1 / 2 : ℝ) ^ d i = ∑ i, (2 : ℝ) ^ (D - d i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one, pow_sub₀ _ (by norm_num) (hd i), div_eq_mul_inv]
  exact ⟨by rw [← e]; exact mul_le_of_le_one_right (by positivity) hk, fun i => pow_le_one₀ (by norm_num) (by norm_num), e⟩
