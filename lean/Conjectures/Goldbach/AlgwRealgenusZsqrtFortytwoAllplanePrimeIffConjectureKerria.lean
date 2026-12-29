import Mathlib

theorem Conjectures.Goldbach.AlgwRealgenusZsqrtFortytwoAllplanePrimeIffConjectureKerria : (∀ (m n : ℕ), ((50 * m + 43 * n) % 223 = 114 ∧ n - m = 144 ∧ Nat.Prime n ∧ m % 379 = 217 ∧ Nat.succ m = m + 1 ∧ 121 * m - 99 * n = 740938 ∧ Nat.Prime m) → (Nat.Prime m ∧ Nat.Prime n ∧ n - m = 144) ∧ (Nat.succ m = m + 1 ∧ m % 379 = 217 ∧ (50 * m + 43 * n) % 223 = 114 ∧ 121 * m - 99 * n = 740938)) := by
  intros; tauto
