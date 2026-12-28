import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.Goldbach.CkSqrtUnconditionalLiouvilleRegister : (∀ (v w : ℕ), v > 22100 → Nat.Prime w → 10 * v + 21 * w = 688039 → w - v = 106 → Nat.Prime v → (15 * v + 7 * w) % 97 = 23 → v % 101 = 4 → (Nat.Prime v ∧ v % 101 = 4 ∧ 10 * v + 21 * w = 688039 ∧ v > 22100) ∧ (Nat.Prime w ∧ w - v = 106 ∧ (15 * v + 7 * w) % 97 = 23)) := by
  intros
  simp_all
