import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.Goldbach.LinnikThreeCarryShortPrimeFirstMomentMomentNote : (∀ (u v : ℕ), 7 * v - 3 * u = 79018 → u < v → u % 31 = 5 → Nat.Prime u → (4 * u + 9 * v) % 73 = 71 → u + v = 39284 → (Nat.Prime u ∧ (4 * u + 9 * v) % 73 = 71 ∧ 7 * v - 3 * u = 79018) ∧ (u + v = 39284 ∧ u % 31 = 5 ∧ u < v)) := by
  intros
  simp_all
