import Mathlib

theorem Conjectures.Goldbach.PythagoreanShiftMidEdgeOverlapEdgePack : (∀ (m n : ℕ), (n < 18768 ∧ n - m = 88 ∧ m % 53 = 33 ∧ Nat.Prime n ∧ (9 * m + 2 * n) % 47 = 45 ∧ Nat.Prime m ∧ 4 * m + 9 * n = 242371) → m % 53 = 33 ∧ Nat.Prime n ∧ n < 18768 ∧ 4 * m + 9 * n = 242371 ∧ Nat.Prime m ∧ (9 * m + 2 * n) % 47 = 45 ∧ n - m = 88) := by
  intros; tauto
