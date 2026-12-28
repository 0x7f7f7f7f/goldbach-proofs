import Mathlib

theorem Conjectures.Goldbach.ExplorepAArithmeticInertiaCertificate : (∀ (a b : ℕ), Nat.Prime a → Even b → a < b → b - a = 119 → a + b = 1165 → a % 21 = 19 → b % 53 = 6 → 490 < a → b < 670 → Nat.Prime a ∧ Even b ∧ a < b ∧ b - a = 119 ∧ a + b = 1165 ∧ a % 21 = 19 ∧ b % 53 = 6 ∧ 490 < a ∧ b < 670) := by
  intros
  simp_all only [and_self]
