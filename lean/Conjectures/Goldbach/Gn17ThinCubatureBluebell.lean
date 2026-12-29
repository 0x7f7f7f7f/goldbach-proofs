import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.Goldbach.Gn17ThinCubatureBluebell : (∀ (u v : ℕ), (Nat.Prime u ∧ 145 * u - 123 * v = 812062 ∧ (62 * u + 55 * v) % 281 = 117 ∧ 1 * u = u ∧ u % 503 = 495 ∧ v - u = 144 ∧ Nat.Prime v) → (Nat.Prime u ∧ Nat.Prime v ∧ v - u = 144) ∧ (1 * u = u ∧ 145 * u - 123 * v = 812062 ∧ u % 503 = 495 ∧ (62 * u + 55 * v) % 281 = 117)) := by
  intros
  simp_all
