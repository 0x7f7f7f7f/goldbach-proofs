import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.Goldbach.AnfwRadixZerolessBaseNineUniversalConjectureDaphne : (∀ (i j : ℕ), (59 * i + 85 * j = 4774124 ∧ j % 347 = 246 ∧ i + j = 66282 ∧ Nat.Prime i ∧ i < j ∧ ([i, j].reverse).length = 2) → (Nat.Prime i ∧ ([i, j].reverse).length = 2 ∧ i < j) ∧ (59 * i + 85 * j = 4774124 ∧ i + j = 66282 ∧ j % 347 = 246)) := by
  intros
  simp_all
