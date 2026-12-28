import Mathlib

theorem Conjectures.Goldbach.Gn33EdgePumpCertificate : (∀ (a b c : ℕ), a < b → b < c → a + b = 240 → b + c = 336 → a + c = 288 → c - a = 96 → Even a → b % 16 = 0 → a + b + c = 432 → a < b ∧ b < c ∧ a + b = 240 ∧ b + c = 336 ∧ a + c = 288 ∧ c - a = 96 ∧ Even a ∧ b % 16 = 0 ∧ a + b + c = 432) := by
  intro a b c h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
