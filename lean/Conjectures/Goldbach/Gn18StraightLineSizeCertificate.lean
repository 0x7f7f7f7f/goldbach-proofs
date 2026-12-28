import Mathlib

theorem Conjectures.Goldbach.Gn18StraightLineSizeCertificate : (∀ (a b c : ℕ), Nat.Prime a → Nat.Prime b → Nat.Prime c → a < b → b < c → c - a = 74 → a + b + c = 521 → b % 12 = 5 → c % 9 = 4 → Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧ a < b ∧ b < c ∧ c - a = 74 ∧ a + b + c = 521 ∧ b % 12 = 5 ∧ c % 9 = 4) := by
  intros
  simp_all only [and_self]
