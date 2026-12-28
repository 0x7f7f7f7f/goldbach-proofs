import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.Goldbach.Watt1995MultiplicativeExceptionalMaassLargeSieveCompanion : (∀ (p q : ℕ), q - p = 90 → Nat.Prime p → (11 * p + 13 * q) % 79 = 29 → Nat.Prime q → 20 * p - 9 * q = 237461 → p > 21600 → q % 89 = 35 → (Nat.Prime q ∧ (11 * p + 13 * q) % 79 = 29) ∧ (20 * p - 9 * q = 237461 ∧ Nat.Prime p ∧ p > 21600 ∧ q - p = 90 ∧ q % 89 = 35)) := by
  intros
  simp_all
