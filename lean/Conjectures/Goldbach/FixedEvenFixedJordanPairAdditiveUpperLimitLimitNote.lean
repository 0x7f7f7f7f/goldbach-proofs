import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.Goldbach.FixedEvenFixedJordanPairAdditiveUpperLimitLimitNote : (∀ (s t : ℕ), (Nat.Prime s ∧ t < 20184 ∧ t - s = 80 ∧ s % 61 = 13 ∧ Nat.Prime t ∧ (8 * s + 7 * t) % 47 = 28 ∧ 9 * t - 4 * s = 100825) → t < 20184 ∧ 9 * t - 4 * s = 100825 ∧ Nat.Prime t ∧ Nat.Prime s ∧ (8 * s + 7 * t) % 47 = 28 ∧ t - s = 80 ∧ s % 61 = 13) := by
  intros
  simp_all
