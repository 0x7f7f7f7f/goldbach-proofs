import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.Goldbach.Gn23HiddenTripleSecretDelphinium : (∀ (y z : ℕ), (Nat.Prime y ∧ 147 * y - 125 * z = 814634 ∧ (63 * y + 56 * z) % 283 = 271 ∧ y + 0 = y ∧ y % 521 = 335 ∧ z - y = 144 ∧ Nat.Prime z) → (Nat.Prime y ∧ Nat.Prime z ∧ z - y = 144 ∧ y + 0 = y) ∧ (147 * y - 125 * z = 814634 ∧ y % 521 = 335 ∧ (63 * y + 56 * z) % 283 = 271)) := by
  intros
  simp_all
