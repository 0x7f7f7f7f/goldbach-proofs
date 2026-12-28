import Mathlib

theorem Conjectures.Goldbach.OneSidedModelComparisonEpsilonLower20261206ModelNote : (∀ (y z : ℕ), (y > 17842 ∧ 9 * y + 2 * z = 197315 ∧ Nat.Prime z ∧ (6 * y + 7 * z) % 47 = 27 ∧ Nat.Prime y ∧ z % 61 = 18 ∧ z - y = 92) → (Nat.Prime y ∧ z % 61 = 18 ∧ y > 17842 ∧ z - y = 92) ∧ (9 * y + 2 * z = 197315 ∧ (6 * y + 7 * z) % 47 = 27 ∧ Nat.Prime z)) := by
  intros; tauto
