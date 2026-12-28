import Mathlib

theorem Conjectures.Goldbach.Gn37PrimeCrossoverCertificate : (∀ (a b c : ℕ), Nat.Prime a → Nat.Prime b → Nat.Prime c → a < b → b < c → c - a = 80 → a + b + c = 685 → b % 17 = 2 → c % 24 = 7 → Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧ a < b ∧ b < c ∧ c - a = 80 ∧ a + b + c = 685 ∧ b % 17 = 2 ∧ c % 24 = 7) := by
  exact fun _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
