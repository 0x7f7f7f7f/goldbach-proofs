import Mathlib

theorem Conjectures.Goldbach.Gs08AdversarialPhasesCertificate : (∀ (a b c : ℕ), Nat.Prime a → Nat.Prime b → Nat.Prime c → a < b → b < c → c - a = 156 → a + b + c = 1109 → b % 19 = 6 → c % 31 = 15 → Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧ a < b ∧ b < c ∧ c - a = 156 ∧ a + b + c = 1109 ∧ b % 19 = 6 ∧ c % 31 = 15) := by
  intros
  simp_all only [and_self]
