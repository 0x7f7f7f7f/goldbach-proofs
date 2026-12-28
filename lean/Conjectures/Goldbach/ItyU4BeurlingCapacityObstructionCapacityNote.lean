import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.Goldbach.ItyU4BeurlingCapacityObstructionCapacityNote : (∀ (h i : ℕ), ((7 * h + 6 * i) % 53 = 52 ∧ Nat.Prime h ∧ 11 * h - 4 * i = 138675 ∧ h > 19774 ∧ Nat.Prime i ∧ i % 67 = 28 ∧ i - h = 74) → (i - h = 74 ∧ h > 19774 ∧ Nat.Prime h) ∧ (i % 67 = 28 ∧ Nat.Prime i ∧ (7 * h + 6 * i) % 53 = 52 ∧ 11 * h - 4 * i = 138675)) := by
  intros
  simp_all
