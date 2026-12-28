import Mathlib

theorem Conjectures.Goldbach.AnfoCometMultiplicityFiveSharpConjecturePillar : (∀ (r s : ℕ), (18 * r + 12 * s) % 73 = 22 → s - r = 96 → Nat.Prime r → r ^ 0 = 1 → 43 * r - 25 * s = 457698 → Nat.Prime s → s % 79 = 61 → Nat.Prime s ∧ r ^ 0 = 1 ∧ 43 * r - 25 * s = 457698 ∧ Nat.Prime r ∧ (18 * r + 12 * s) % 73 = 22 ∧ s - r = 96 ∧ s % 79 = 61) := by
  classical
  intro r s h0 h1 h2 h3 h4 h5 h6
  exact ⟨h5, h3, h4, h2, h0, h1, h6⟩
