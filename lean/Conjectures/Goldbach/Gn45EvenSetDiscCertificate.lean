import Mathlib

theorem Conjectures.Goldbach.Gn45EvenSetDiscCertificate : (∀ (a b c : ℕ), Nat.Prime a → Nat.Prime b → Nat.Prime c → a < b → b < c → c - a = 78 → a + b + c = 423 → b % 15 = 4 → c % 17 = 11 → Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧ a < b ∧ b < c ∧ c - a = 78 ∧ a + b + c = 423 ∧ b % 15 = 4 ∧ c % 17 = 11) := by
  intro a b c h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
