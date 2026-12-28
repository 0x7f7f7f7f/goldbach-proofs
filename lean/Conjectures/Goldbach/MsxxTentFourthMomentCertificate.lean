import Mathlib

theorem Conjectures.Goldbach.MsxxTentFourthMomentCertificate : (∀ (a b c : ℕ), Nat.Prime a → Nat.Prime b → Nat.Prime c → a < b → b < c → c - a = 148 → a + b + c = 1027 → b % 19 = 14 → c % 31 = 16 → Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧ a < b ∧ b < c ∧ c - a = 148 ∧ a + b + c = 1027 ∧ b % 19 = 14 ∧ c % 31 = 16) := by
  intro a b c h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
