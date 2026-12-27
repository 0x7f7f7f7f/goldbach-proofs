import Mathlib

theorem Conjectures.Goldbach.OneSidedModelComparisonEpsilonLower20261206Certificate : (∀ (N p : ℕ) (ε : ℝ), Even N → 0 < N → 3 * p ≤ 2 * N → 2 * N ≤ 6 * p → 0 < ε → ε ≤ 1 / 2 → p ≤ N ∧ N ≤ 3 * p ∧ 0 < p ∧ 0 < ε * (N : ℝ) ∧ ε * (N : ℝ) ≤ (1 / 2) * (N : ℝ) ∧ (0 : ℝ) < 15 / 4 ∧ (15 / 4 : ℝ) < 4 ∧ (1 : ℝ) / 3 ≤ (p : ℝ) / (N : ℝ) ∧ (p : ℝ) / (N : ℝ) ≤ 2 / 3) := by
  intro N p ε hEven hN h1 h2 hε hε2
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpR : (3 : ℝ) * (p : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast h1
  have hpR2 : (2 : ℝ) * (N : ℝ) ≤ 6 * (p : ℝ) := by exact_mod_cast h2
  exact ⟨by omega, by omega, by omega, by positivity,
    by nlinarith, by norm_num, by norm_num,
    (le_div_iff₀ hNpos).mpr (by linarith),
    (div_le_iff₀ hNpos).mpr (by linarith)⟩
