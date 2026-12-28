import Mathlib

theorem Conjectures.Goldbach.BinaryShiftDyadicBandMassCertificate : (∀ (k e p : ℕ), k / 4 + 1 ≤ e → e ≤ k / 2 → 0 < 2 ^ k - 2 ^ e → Nat.Prime p → 2 ^ k - 2 ^ e ≤ 3 * p → 3 * p ≤ 2 * (2 ^ k - 2 ^ e) → k / 4 + 1 ≤ e ∧ e ≤ k / 2 ∧ 2 ^ k - 2 ^ e ≤ 3 * p ∧ 3 * p ≤ 2 * (2 ^ k - 2 ^ e) ∧ Nat.Prime p ∧ (1 : ℝ) / 3 ≤ (p : ℝ) / ((2 ^ k - 2 ^ e : ℕ) : ℝ) ∧ (p : ℝ) / ((2 ^ k - 2 ^ e : ℕ) : ℝ) ≤ 2 / 3 ∧ 0 < p ∧ e ≤ k) := by
  intro k e p h1 h2 hm hp h3 h4
  have hmR : (0 : ℝ) < ((2 ^ k - 2 ^ e : ℕ) : ℝ) := by exact_mod_cast hm
  have h3R : ((2 ^ k - 2 ^ e : ℕ) : ℝ) ≤ 3 * (p : ℝ) := by exact_mod_cast h3
  have h4R : 3 * (p : ℝ) ≤ 2 * ((2 ^ k - 2 ^ e : ℕ) : ℝ) := by exact_mod_cast h4
  exact ⟨h1, h2, h3, h4, hp, (le_div_iff₀ hmR).mpr (by linarith),
    (div_le_iff₀ hmR).mpr (by linarith), hp.pos, by omega⟩
