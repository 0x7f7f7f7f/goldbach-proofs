import Mathlib

theorem Conjectures.Goldbach.LinnikTwoCarryShortPrimeFirstMomentCarryNote : (∀ (c d : ℕ), d % 79 = 66 → Nat.Prime c → c > 20190 → d - c = 82 → Nat.Prime d → (8 * c + 9 * d) % 61 = 52 → 14 * c - 5 * d = 182173 → (Nat.Prime d ∧ (8 * c + 9 * d) % 61 = 52 ∧ Nat.Prime c) ∧ (14 * c - 5 * d = 182173 ∧ c > 20190 ∧ d - c = 82 ∧ d % 79 = 66)) := by
  intros; tauto
