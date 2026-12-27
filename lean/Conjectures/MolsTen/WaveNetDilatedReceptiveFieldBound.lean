import Mathlib

theorem Conjectures.MolsTen.WaveNetDilatedReceptiveFieldBound : ∀ (k : ℝ) (n : ℕ), 1 ≤ k → ∑ i ∈ Finset.range n, (k - 1) * 2 ^ i = (k - 1) * (2 ^ n - 1) ∧ 1 + ∑ i ∈ Finset.range n, (k - 1) * 2 ^ i ≤ 1 + (k - 1) * 2 ^ n ∧ (k = 2 → 1 + ∑ i ∈ Finset.range n, (k - 1) * 2 ^ i = 2 ^ n) := by
  intro k n hk
  have hsum : ∑ i ∈ Finset.range n, (k - 1) * 2 ^ i =
      (k - 1) * (2 ^ n - 1) := by
    rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) n]
    ring
  refine ⟨hsum, ?_, ?_⟩
  · rw [hsum]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk)
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n)]
  · intro h
    rw [hsum, h]
    ring
