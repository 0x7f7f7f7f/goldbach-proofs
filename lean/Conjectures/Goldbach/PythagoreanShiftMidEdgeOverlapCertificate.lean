import Mathlib

theorem Conjectures.Goldbach.PythagoreanShiftMidEdgeOverlapCertificate : (∀ (N a k : ℕ), Even N → 4 ≤ N → 1 ≤ k → 30 ∣ k → N ≤ 3 * a → 3 * a ≤ 2 * N → 32 * k ^ 2 + 2 ≤ a → a + 18 * k ^ 2 + 2 ≤ N → Nat.Prime (a - 32 * k ^ 2) → a ≤ N ∧ 32 * k ^ 2 < a ∧ 18 * k ^ 2 < N - a ∧ 0 < a - 32 * k ^ 2 ∧ (1 : ℝ) / 3 ≤ (a : ℝ) / (N : ℝ) ∧ (a : ℝ) / (N : ℝ) ≤ 2 / 3 ∧ 30 ∣ k ∧ Nat.Prime (a - 32 * k ^ 2) ∧ 0 < k) := by
  intro N a k hEven hN hk h30 h1 h2 hleft hright hprime
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have haR : (N : ℝ) ≤ 3 * (a : ℝ) := by exact_mod_cast h1
  have haR2 : (3 : ℝ) * (a : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast h2
  exact ⟨by omega, by omega, by omega, hprime.pos,
    (le_div_iff₀ hNpos).mpr (by linarith),
    (div_le_iff₀ hNpos).mpr (by linarith), h30, hprime, hk⟩
