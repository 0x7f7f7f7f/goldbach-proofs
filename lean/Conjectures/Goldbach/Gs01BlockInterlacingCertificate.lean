import Mathlib

theorem Conjectures.Goldbach.Gs01BlockInterlacingCertificate : (∀ (a b c : ℕ), Nat.Prime a → Nat.Prime b → Nat.Prime c → a < b → b < c → c - a = 90 → a + b + c = 855 → b % 17 = 11 → c % 23 = 9 → Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧ a < b ∧ b < c ∧ c - a = 90 ∧ a + b + c = 855 ∧ b % 17 = 11 ∧ c % 23 = 9) := by
  intro a b c h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
