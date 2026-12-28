import Mathlib

theorem Conjectures.Goldbach.BlueCentralChenLargeFactorCapCertificate : (∀ (N p q : ℕ), Even N → 4 ≤ N → Nat.Prime p → N ≤ 4 * p → 4 * p ≤ 3 * N → Nat.Prime q → Nat.Prime ((N - p) / q) → N < q ^ 6 → N < q ^ 4 → (1 : ℝ) / 4 ≤ (p : ℝ) / (N : ℝ) ∧ (p : ℝ) / (N : ℝ) ≤ 3 / 4 ∧ N < q ^ 4 ∧ N < q ^ 6 ∧ Nat.Prime q ∧ Nat.Prime ((N - p) / q) ∧ p ≤ N ∧ (1 : ℝ) < 13 / 10 ∧ (13 / 10 : ℝ) < 2) := by
  intro N p q hEven hN hp h1 h2 hq hdiv h6 h4
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h1R : (N : ℝ) ≤ 4 * (p : ℝ) := by exact_mod_cast h1
  have h2R : (4 : ℝ) * (p : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast h2
  exact ⟨(le_div_iff₀ hNR).mpr (by linarith),
    (div_le_iff₀ hNR).mpr (by linarith), h4, h6, hq, hdiv, by omega,
    by norm_num, by norm_num⟩
