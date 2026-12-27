import Mathlib

theorem Conjectures.MolsTen.ExponentialMovingAverageWeightIdentity : ∀ (n : ℕ) (s : ℕ → ℝ) (α x : ℝ), 0 ≤ α → α ≤ 1 → (∀ k, k < n → s (k + 1) = (1 - α) * s k + α * x) → α * ∑ i ∈ Finset.range n, (1 - α) ^ i = 1 - (1 - α) ^ n ∧ s n = (1 - α) ^ n * s 0 + (1 - (1 - α) ^ n) * x ∧ 0 ≤ (1 - α) ^ n ∧ (1 - α) ^ n ≤ 1 ∧ (s 0 ≤ x → s 0 ≤ s n ∧ s n ≤ x) := by
  intro n s α x hα0 hα1 hrec
  have hbase0 : (0 : ℝ) ≤ 1 - α := by linarith
  have hbase1 : (1 : ℝ) - α ≤ 1 := by linarith
  have hpow0 : 0 ≤ (1 - α) ^ n := pow_nonneg hbase0 n
  have hpow1 : (1 - α) ^ n ≤ 1 := pow_le_one₀ hbase0 hbase1
  have hweights : α * ∑ i ∈ Finset.range n, (1 - α) ^ i
      = 1 - (1 - α) ^ n := by
    have h := mul_geom_sum (1 - α) n
    linear_combination -h
  have hformula : ∀ m : ℕ, m ≤ n →
      s m = (1 - α) ^ m * s 0 + (1 - (1 - α) ^ m) * x := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hmn : m < n := by omega
      rw [hrec m hmn, ih (le_of_lt hmn)]
      ring
  have hmain := hformula n le_rfl
  refine ⟨hweights, hmain, hpow0, hpow1, fun hle => ⟨?_, ?_⟩⟩
  · have h := mul_nonneg (show (0 : ℝ) ≤ 1 - (1 - α) ^ n by linarith)
      (show (0 : ℝ) ≤ x - s 0 by linarith)
    nlinarith [hmain, h]
  · have h := mul_nonneg hpow0 (show (0 : ℝ) ≤ x - s 0 by linarith)
    nlinarith [hmain, h]
