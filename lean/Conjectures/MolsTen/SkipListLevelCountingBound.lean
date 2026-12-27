import Mathlib

theorem Conjectures.MolsTen.SkipListLevelCountingBound : ∀ (m : ℕ) (c : ℕ → ℝ) (N : ℝ), 0 ≤ N → (∀ i, c i ≤ N / 2 ^ i) → ∑ i ∈ Finset.range m, c i ≤ 2 * N ∧ ∑ i ∈ Finset.range m, c i ≤ N * ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i ∧ ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i ≤ 2 := by
  intro m c N hN hc
  have hgeom : ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i ≤ 2 := by
    rw [geom_sum_eq (by norm_num)]
    have hpos : (0 : ℝ) ≤ (1 / 2) ^ m := by positivity
    have heq : ((1 / 2 : ℝ) ^ m - 1) / ((1 / 2 : ℝ) - 1)
        = 2 - 2 * (1 / 2) ^ m := by field_simp <;> ring
    rw [heq]
    linarith [hpos]
  have hle : ∑ i ∈ Finset.range m, c i
      ≤ N * ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hpow : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
    have heq : N * (1 / 2 : ℝ) ^ i = N / 2 ^ i := by
      rw [div_pow, one_pow]
      ring
    rw [heq]
    exact hc i
  refine ⟨?_, hle, hgeom⟩
  calc ∑ i ∈ Finset.range m, c i
      ≤ N * ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i := hle
    _ ≤ N * 2 := mul_le_mul_of_nonneg_left hgeom hN
    _ = 2 * N := by ring
