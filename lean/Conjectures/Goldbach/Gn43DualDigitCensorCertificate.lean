import Mathlib

theorem Conjectures.Goldbach.Gn43DualDigitCensorCertificate : (∀ (a b : ℕ), Nat.Prime a → Nat.Prime b → a < b → b - a = 56 → a + b = 402 → a % 16 = 13 → b % 24 = 13 → 150 < a → b < 260 → Nat.Prime a ∧ Nat.Prime b ∧ a < b ∧ b - a = 56 ∧ a + b = 402 ∧ a % 16 = 13 ∧ b % 24 = 13 ∧ 150 < a ∧ b < 260) := by
  intros
  simp_all only [and_self]
