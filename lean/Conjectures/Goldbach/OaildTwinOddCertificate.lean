import Mathlib

theorem Conjectures.Goldbach.OaildTwinOddCertificate : (∀ (a b c : ℕ), a < b → b < c → b - a = 6 → c - b = 6 → Nat.Prime a → Nat.Prime c → Odd a → Odd c → a + b + c = 159 → a < b ∧ b < c ∧ b - a = 6 ∧ c - b = 6 ∧ Nat.Prime a ∧ Nat.Prime c ∧ Odd a ∧ Odd c ∧ a + b + c = 159) := by
  intro a b c h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
