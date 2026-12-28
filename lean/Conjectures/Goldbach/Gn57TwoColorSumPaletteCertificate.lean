import Mathlib

theorem Conjectures.Goldbach.Gn57TwoColorSumPaletteCertificate : (∀ (a b c : ℕ), Nat.Prime a → Nat.Prime b → Nat.Prime c → a < b → b < c → c - a = 88 → a + b + c = 613 → b % 17 = 12 → c % 31 = 3 → Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧ a < b ∧ b < c ∧ c - a = 88 ∧ a + b + c = 613 ∧ b % 17 = 12 ∧ c % 31 = 3) := by
  intro a b c h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
