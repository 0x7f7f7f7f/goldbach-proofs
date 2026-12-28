import Mathlib

theorem Conjectures.Goldbach.Gs02UniformWindowSurvivalCertificate : (∀ (a b c : ℕ), Nat.Prime a → Nat.Prime b → Nat.Prime c → a < b → b < c → c - a = 116 → a + b + c = 863 → b % 19 = 15 → c % 29 = 1 → Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧ a < b ∧ b < c ∧ c - a = 116 ∧ a + b + c = 863 ∧ b % 19 = 15 ∧ c % 29 = 1) := by
  intro a b c h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
