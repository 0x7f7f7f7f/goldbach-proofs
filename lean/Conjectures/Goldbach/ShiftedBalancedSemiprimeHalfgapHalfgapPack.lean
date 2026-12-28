import Mathlib

theorem Conjectures.Goldbach.ShiftedBalancedSemiprimeHalfgapHalfgapPack : (∀ (j k : ℕ), j + k = 39948 → j % 43 = 28 → Nat.Prime j → 6 * j + 11 * k = 339743 → (5 * j + 8 * k) % 71 = 55 → j < k → j % 43 = 28 ∧ j < k ∧ 6 * j + 11 * k = 339743 ∧ Nat.Prime j ∧ (5 * j + 8 * k) % 71 = 55 ∧ j + k = 39948) := by
  classical
  intro j k h0 h1 h2 h3 h4 h5
  exact ⟨h1, h5, h3, h2, h4, h0⟩
