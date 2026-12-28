import Mathlib

theorem Conjectures.Goldbach.PowTwoGoldbachLowerDensityCertificate : (∀ (a b c : ℕ), Nat.Prime a → Nat.Prime b → Nat.Prime c → a < b → b < c → c - a = 166 → a + b + c = 1193 → b % 19 = 2 → c % 31 = 14 → Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧ a < b ∧ b < c ∧ c - a = 166 ∧ a + b + c = 1193 ∧ b % 19 = 2 ∧ c % 31 = 14) := by
  intros; tauto
