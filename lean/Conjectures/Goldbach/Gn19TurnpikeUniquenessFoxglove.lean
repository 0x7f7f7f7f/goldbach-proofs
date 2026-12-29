import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.Goldbach.Gn19TurnpikeUniquenessFoxglove : (∀ (w x : ℕ), 79 * w + 105 * x = 6905368 → x - w = 144 → Nat.Prime w → Nat.Prime x → w * x = x * w → x % 479 = 229 → (Nat.Prime w ∧ w * x = x * w ∧ Nat.Prime x) ∧ (79 * w + 105 * x = 6905368 ∧ x % 479 = 229 ∧ x - w = 144)) := by
  intros
  simp_all
