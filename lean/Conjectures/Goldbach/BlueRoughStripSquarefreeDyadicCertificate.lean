import Mathlib

theorem Conjectures.Goldbach.BlueRoughStripSquarefreeDyadicCertificate : (∀ (N p s j : ℕ), Even N → 4 ≤ N → Nat.Prime p → N < 3 * p → 3 * p < 2 * N → Nat.Prime s → 2 ^ j ≤ s → s ≤ 2 ^ (j + 1) - 1 → N < s ^ 6 → s ^ 5 ≤ N → Squarefree (N - p) → p < N ∧ (1 : ℝ) / 3 < (p : ℝ) / (N : ℝ) ∧ (p : ℝ) / (N : ℝ) < 2 / 3 ∧ 2 ^ j ≤ s ∧ s < 2 ^ (j + 1) ∧ s ^ 5 ≤ N ∧ N < s ^ 6 ∧ Squarefree (N - p) ∧ 0 < s) := by
  intro N p s j hEven hN hp h1 h2 hs hj1 hj2 h6 h5 hsq
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hpR : (N : ℝ) < 3 * (p : ℝ) := by exact_mod_cast h1
  have hpR2 : (3 : ℝ) * (p : ℝ) < 2 * (N : ℝ) := by exact_mod_cast h2
  have hpow : 0 < 2 ^ (j + 1) := pow_pos (by norm_num) _
  exact ⟨by omega, (lt_div_iff₀ hNpos).mpr (by linarith),
    (div_lt_iff₀ hNpos).mpr (by linarith), hj1, by omega, h5, h6, hsq, hs.pos⟩
