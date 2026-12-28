import Mathlib

theorem Conjectures.Goldbach.Gn50ConstantSumPrismCertificate : (∀ (a b c : ℕ), a < b → b < c → b - a = 48 → c - b = 48 → a + b + c = 576 → a % 16 = 0 → c % 20 = 0 → Even b → c < 250 → a < b ∧ b < c ∧ b - a = 48 ∧ c - b = 48 ∧ a + b + c = 576 ∧ a % 16 = 0 ∧ c % 20 = 0 ∧ Even b ∧ c < 250) := by
  intro a b c h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
