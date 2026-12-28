import Mathlib

theorem Conjectures.Goldbach.Ogp14MeanCertificate : (∀ (a b c : ℕ), Nat.Prime a → Nat.Prime b → Nat.Prime c → a < b → b < c → c - a = 156 → a + b + c = 1161 → b % 19 = 3 → c % 31 = 2 → Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧ a < b ∧ b < c ∧ c - a = 156 ∧ a + b + c = 1161 ∧ b % 19 = 3 ∧ c % 31 = 2) := by
  intro a b c h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
