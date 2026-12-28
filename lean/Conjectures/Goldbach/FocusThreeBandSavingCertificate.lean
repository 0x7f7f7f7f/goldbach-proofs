import Mathlib

theorem Conjectures.Goldbach.FocusThreeBandSavingCertificate : (∀ (a b c : ℕ), Nat.Prime a → Nat.Prime b → Nat.Prime c → a < b → b < c → c - a = 148 → a + b + c = 1073 → b % 19 = 17 → c % 31 = 28 → Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧ a < b ∧ b < c ∧ c - a = 148 ∧ a + b + c = 1073 ∧ b % 19 = 17 ∧ c % 31 = 28) := by
  intro a b c h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
