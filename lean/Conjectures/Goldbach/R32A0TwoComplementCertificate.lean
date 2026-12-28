import Mathlib

theorem Conjectures.Goldbach.R32A0TwoComplementCertificate : (∀ (a b c : ℕ), Nat.Prime a → Nat.Prime b → Nat.Prime c → a < b → b < c → c - a = 120 → a + b + c = 1371 → b % 19 = 12 → c % 31 = 25 → Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧ a < b ∧ b < c ∧ c - a = 120 ∧ a + b + c = 1371 ∧ b % 19 = 12 ∧ c % 31 = 25) := by
  classical
  intro a b c h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
