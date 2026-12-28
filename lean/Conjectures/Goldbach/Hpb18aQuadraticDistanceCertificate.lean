import Mathlib

theorem Conjectures.Goldbach.Hpb18aQuadraticDistanceCertificate : (∀ (a b : ℕ), Nat.Prime a → Nat.Prime b → a < b → b - a = 96 → a + b = 1718 → a % 23 = 6 → b % 53 = 6 → 780 < a → b < 940 → Nat.Prime a ∧ Nat.Prime b ∧ a < b ∧ b - a = 96 ∧ a + b = 1718 ∧ a % 23 = 6 ∧ b % 53 = 6 ∧ 780 < a ∧ b < 940) := by
  intros
  simp_all only [and_self]
