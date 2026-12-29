import Mathlib

theorem Conjectures.Goldbach.AnfoCometMultiplicityTwoSharpConjectureQuince : (∀ (u v : ℕ), (Nat.Prime u ∧ 127 * u - 105 * v = 771446 ∧ (53 * u + 46 * v) % 231 = 90 ∧ u + 0 = u ∧ u % 419 = 138 ∧ v - u = 144 ∧ Nat.Prime v) → (Nat.Prime u ∧ Nat.Prime v ∧ v - u = 144) ∧ (u + 0 = u ∧ 127 * u - 105 * v = 771446 ∧ u % 419 = 138 ∧ (53 * u + 46 * v) % 231 = 90)) := by
  intros; tauto
