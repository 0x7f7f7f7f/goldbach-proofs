import Mathlib

theorem Conjectures.Goldbach.FrontierKloostermanModulatedSevenOver32Cert : (∀ (a b : ℕ), Nat.Prime b → a + b = 5902 → Nat.Prime a → b < 3030 → a % 29 = 3 → b - a = 96 → 2870 < a → b % 41 = 6 → 2870 < a ∧ Nat.Prime a ∧ b % 41 = 6 ∧ a + b = 5902 ∧ Nat.Prime b ∧ b - a = 96 ∧ b < 3030 ∧ a % 29 = 3) := by
  classical
  intro a b h0 h1 h2 h3 h4 h5 h6 h7
  exact ⟨h6, h2, h7, h1, h0, h5, h3, h4⟩
