import Mathlib

theorem Conjectures.MolsTen.RetnetRetentionDecayBound : ∀ (gamma : ℝ) (n : ℕ), 0 ≤ gamma → gamma < 1 → gamma ^ n ≤ 1 ∧ (1 - gamma) * ∑ i ∈ Finset.range n, gamma ^ i = 1 - gamma ^ n ∧ ∑ i ∈ Finset.range n, gamma ^ i ≤ n ∧ gamma ^ (n + 1) ≤ gamma ^ n := by
  intro gamma n hg0 hg1
  have hle : ∑ i ∈ Finset.range n, gamma ^ i ≤ n := by
    have h := Finset.sum_le_card_nsmul (Finset.range n)
      (fun i => gamma ^ i) 1
      (fun i _ => pow_le_one₀ hg0 hg1.le)
    rwa [Finset.card_range, nsmul_eq_mul, mul_one] at h
  refine ⟨pow_le_one₀ hg0 hg1.le, by
    calc (1 - gamma) * ∑ i ∈ Finset.range n, gamma ^ i
        = -((gamma - 1) * ∑ i ∈ Finset.range n, gamma ^ i) := by ring
      _ = -(gamma ^ n - 1) := by rw [mul_geom_sum]
      _ = 1 - gamma ^ n := by ring, hle, by
    rw [pow_succ]
    have h := mul_le_mul_of_nonneg_left hg1.le
      (pow_nonneg hg0 n)
    simpa using h⟩
