import Mathlib

theorem Conjectures.Goldbach.Gs06SeparatedSilverCertificate : (∀ (a b c : ℕ), Nat.Prime a → Nat.Prime b → Nat.Prime c → a < b → b < c → c - a = 150 → a + b + c = 1029 → b % 17 = 14 → c % 29 = 15 → Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧ a < b ∧ b < c ∧ c - a = 150 ∧ a + b + c = 1029 ∧ b % 17 = 14 ∧ c % 29 = 15) := by
  intro a b c h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
