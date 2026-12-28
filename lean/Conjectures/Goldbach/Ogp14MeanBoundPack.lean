import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.Goldbach.Ogp14MeanBoundPack : (∀ (r s : ℕ), ((2 * r + s) % 37 = 1 ∧ Nat.Prime r ∧ r + 2 * s = 40569 ∧ s - r = 90 ∧ s % 29 = 10 ∧ r < s) → r + 2 * s = 40569 ∧ s - r = 90 ∧ s % 29 = 10 ∧ Nat.Prime r ∧ (2 * r + s) % 37 = 1 ∧ r < s) := by
  intros
  simp_all
