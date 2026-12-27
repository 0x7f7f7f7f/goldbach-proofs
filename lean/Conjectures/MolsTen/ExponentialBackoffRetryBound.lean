import Mathlib

theorem Conjectures.MolsTen.ExponentialBackoffRetryBound : ∀ (d : ℝ) (n : ℕ), 0 ≤ d → ∑ i ∈ Finset.range n, d * 2 ^ i = d * (2 ^ n - 1) ∧ ∑ i ∈ Finset.range n, d * 2 ^ i ≤ d * 2 ^ n ∧ d * 2 ^ n ≤ d * 2 ^ (n + 1) := by
  intro d n hd
  have hsum : ∑ i ∈ Finset.range n, d * 2 ^ i = d * (2 ^ n - 1) := by
    rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) n]
    ring
  refine ⟨hsum, ?_, ?_⟩
  · rw [hsum]; nlinarith [mul_nonneg hd (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n)]
  · have h1 : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
    exact mul_le_mul_of_nonneg_left h1 hd
