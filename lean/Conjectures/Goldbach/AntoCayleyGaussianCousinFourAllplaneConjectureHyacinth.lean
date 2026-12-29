import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.Goldbach.AntoCayleyGaussianCousinFourAllplaneConjectureHyacinth : (∀ (y z : ℕ), ((49 * y + 42 * z) % 211 = 63 ∧ Nat.Prime y ∧ Nat.Prime z ∧ 119 * y - 97 * z = 731590 ∧ z - y = 144 ∧ z % 367 = 269 ∧ y % 1 = 0) → (Nat.Prime y ∧ 119 * y - 97 * z = 731590 ∧ z - y = 144) ∧ (Nat.Prime z ∧ z % 367 = 269 ∧ y % 1 = 0 ∧ (49 * y + 42 * z) % 211 = 63)) := by
  intros
  simp_all
