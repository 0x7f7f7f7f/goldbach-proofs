import Mathlib

theorem Conjectures.Goldbach.AntQneg7QuadrantBinaryConjectureBundle : (∀ (t u : ℕ), Nat.Prime t → t > 21900 → u - t = 90 → 21 * t - 10 * u = 240671 → (7 * t + 15 * u) % 71 = 59 → Nat.Prime u → (7 * t + 15 * u) % 71 = 59 ∧ Nat.Prime u ∧ 21 * t - 10 * u = 240671 ∧ Nat.Prime t ∧ u - t = 90 ∧ t > 21900) := by
  intros; tauto
