import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.Goldbach.PythagoreanShiftArbitrarySideFloorOffsetNote : (∀ (p q : ℕ), q % 31 = 5 → Nat.Prime q → (p + q) % 43 = 3 → Nat.Prime p → p + 3 * q = 53500 → p < 13356 → q - p = 88 → (q - p = 88 ∧ p < 13356) ∧ (Nat.Prime p ∧ (p + q) % 43 = 3 ∧ Nat.Prime q ∧ q % 31 = 5 ∧ p + 3 * q = 53500)) := by
  intros
  simp_all
