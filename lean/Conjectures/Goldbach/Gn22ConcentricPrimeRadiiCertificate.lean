import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.Goldbach.Gn22ConcentricPrimeRadiiCertificate : (∀ (a b c : ℕ), a < b → b < c → c - a = 32 → Nat.Prime a → Nat.Prime c → b % 11 = 0 → a + b + c = 367 → a % 8 = 3 → Odd c → a < b ∧ b < c ∧ c - a = 32 ∧ Nat.Prime a ∧ Nat.Prime c ∧ b % 11 = 0 ∧ a + b + c = 367 ∧ a % 8 = 3 ∧ Odd c) := by
  intro x1 x2 x3 h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
