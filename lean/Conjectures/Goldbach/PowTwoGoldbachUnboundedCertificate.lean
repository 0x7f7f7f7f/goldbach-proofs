import Mathlib

theorem Conjectures.Goldbach.PowTwoGoldbachUnboundedCertificate : (∀ (a b c : ℕ), Nat.Prime a → Nat.Prime b → Nat.Prime c → a < b → b < c → c - a = 174 → a + b + c = 1217 → b % 19 = 10 → c % 31 = 26 → Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧ a < b ∧ b < c ∧ c - a = 174 ∧ a + b + c = 1217 ∧ b % 19 = 10 ∧ c % 31 = 26) := by
  intro a b c h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
