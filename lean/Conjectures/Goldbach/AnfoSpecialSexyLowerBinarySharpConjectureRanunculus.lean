import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.Goldbach.AnfoSpecialSexyLowerBinarySharpConjectureRanunculus : (∀ (w x : ℕ), 71 * w + 97 * x = 6038952 → x - w = 144 → Nat.Prime w → Nat.Prime x → w * 1 = w → x % 421 = 222 → (Nat.Prime w ∧ w * 1 = w ∧ Nat.Prime x) ∧ (71 * w + 97 * x = 6038952 ∧ x % 421 = 222 ∧ x - w = 144)) := by
  intros
  simp_all
