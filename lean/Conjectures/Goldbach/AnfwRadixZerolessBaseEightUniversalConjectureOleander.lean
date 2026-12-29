import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.Goldbach.AnfwRadixZerolessBaseEightUniversalConjectureOleander : (∀ (i j : ℕ), j % 251 = 9 → 53 * i + 73 * j = 3852086 → i < j → i + j = 61122 → Nat.Prime i → i + 0 = i → (i + 0 = i ∧ i < j ∧ 53 * i + 73 * j = 3852086) ∧ (Nat.Prime i ∧ i + j = 61122 ∧ j % 251 = 9)) := by
  intros
  simp_all
