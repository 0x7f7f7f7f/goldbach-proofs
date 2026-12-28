import Mathlib

theorem Conjectures.Goldbach.F2tChar2TwinPrimesEveryDegreeNotebook : (∀ (x y : ℕ), x > 22250 → Nat.Prime x → (17 * x + 5 * y) % 103 = 2 → 23 * x - 11 * y = 266668 → Nat.Prime y → y - x = 88 → y % 107 = 28 → (y - x = 88 ∧ y % 107 = 28 ∧ Nat.Prime x) ∧ (23 * x - 11 * y = 266668 ∧ Nat.Prime y ∧ x > 22250 ∧ (17 * x + 5 * y) % 103 = 2)) := by
  intro x y
  tauto
