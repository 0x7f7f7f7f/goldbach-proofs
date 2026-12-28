import Mathlib

theorem Conjectures.Goldbach.Gn31ResidueDuelCertificate : (∀ (a b c : ℕ), a + b = 231 → b + c = 278 → a + c = 255 → a < b → b < c → c - a = 47 → Even a → b % 9 = 1 → a + b + c = 382 → a + b = 231 ∧ b + c = 278 ∧ a + c = 255 ∧ a < b ∧ b < c ∧ c - a = 47 ∧ Even a ∧ b % 9 = 1 ∧ a + b + c = 382) := by
  intro a b c h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
