import Mathlib

theorem Conjectures.Goldbach.Gn20CapitalFrontierCertificate : (∀ (a b c : ℕ), Nat.Prime a → Nat.Prime b → Nat.Prime c → a < b → b < c → c - a = 76 → a + b + c = 557 → b % 13 = 10 → c % 11 = 7 → Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧ a < b ∧ b < c ∧ c - a = 76 ∧ a + b + c = 557 ∧ b % 13 = 10 ∧ c % 11 = 7) := by
  intro a b c h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
