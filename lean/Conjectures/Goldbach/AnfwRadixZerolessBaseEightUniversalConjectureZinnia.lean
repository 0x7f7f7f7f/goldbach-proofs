import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.Goldbach.AnfwRadixZerolessBaseEightUniversalConjectureZinnia : (∀ (s t : ℕ), Nat.Prime s → Nat.Prime t → s ^ 1 = s → 77 * s + 103 * t = 6659172 → s < t → t % 461 = 177 → (Nat.Prime s ∧ Nat.Prime t ∧ s < t ∧ s ^ 1 = s) ∧ (77 * s + 103 * t = 6659172 ∧ t % 461 = 177)) := by
  intros
  simp_all
