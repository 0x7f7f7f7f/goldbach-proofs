import Mathlib

theorem Conjectures.Goldbach.BeaumontThreeTargetWindowCertificate : (∀ (n p q : ℕ), Even n → 4 ≤ n → Nat.Prime p → Nat.Prime q → 3 * p ≤ 2 * n → 2 * n ≤ 6 * p → |(p : ℤ) + (q : ℤ) - (n : ℤ)| ≤ 2 → 3 * p ≤ 2 * n ∧ 2 * n ≤ 6 * p ∧ |(p : ℤ) + (q : ℤ) - (n : ℤ)| ≤ 2 ∧ (1 : ℝ) / 3 ≤ (p : ℝ) / (n : ℝ) ∧ (p : ℝ) / (n : ℝ) ≤ 2 / 3 ∧ 0 < p ∧ 0 < q ∧ p ≤ n ∧ q ≤ n + 2) := by
  intro n p q hEven hn hp hq h1 h2 habs
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1R : (3 : ℝ) * (p : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h1
  have h2R : (2 : ℝ) * (n : ℝ) ≤ 6 * (p : ℝ) := by exact_mod_cast h2
  have habs2 := abs_le.mp habs
  exact ⟨h1, h2, habs, (le_div_iff₀ hnR).mpr (by linarith),
    (div_le_iff₀ hnR).mpr (by linarith), hp.pos, hq.pos, by omega, by omega⟩
