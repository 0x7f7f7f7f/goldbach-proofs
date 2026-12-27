import Mathlib

theorem Conjectures.MolsTen.ExponentialBackoffDelayCountingBound : ∀ (n : ℕ) (d : ℝ), 0 ≤ d → ∑ i ∈ Finset.range n, d * (2 : ℝ) ^ i = d * (2 ^ n - 1) ∧ ∑ i ∈ Finset.range n, d * (2 : ℝ) ^ i ≤ d * 2 ^ n ∧ (∀ i : ℕ, i < n → d * (2 : ℝ) ^ i ≤ d * 2 ^ n) ∧ (d * (2 : ℝ) ^ n = 2 * (d * 2 ^ (n - 1)) ∨ n = 0) := by
  intro n d hd
  have hgeom : ∑ i ∈ Finset.range n, (2 : ℝ) ^ i = 2 ^ n - 1 := by
    rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
    norm_num
  have hsum : ∑ i ∈ Finset.range n, d * (2 : ℝ) ^ i = d * (2 ^ n - 1) := by
    rw [← Finset.mul_sum, hgeom]
  refine ⟨hsum, by rw [hsum]; nlinarith [hd], fun i hi => ?_, ?_⟩
  · apply mul_le_mul_of_nonneg_left _ hd
    exact pow_le_pow_right₀ (by norm_num) (le_of_lt hi)
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · exact Or.inr hn
    · left
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp [pow_succ]
      ring
