import Mathlib

theorem Conjectures.Goldbach.AlgwImaginertQnegSixtysevenAllplanePrimeConjectureMarble : (∀ (j k : ℕ), Nat.Prime j → 44 * j + 57 * k = 2756725 → 1 * j = j → j + k = 54576 → k % 107 = 52 → j < k → 44 * j + 57 * k = 2756725 ∧ Nat.Prime j ∧ k % 107 = 52 ∧ 1 * j = j ∧ j < k ∧ j + k = 54576) := by
  intros
  simp_all only [and_self]
