import Mathlib

theorem Conjectures.Goldbach.AlgfGringAnchorFiveSplitConjectureLarch : (∀ (a b : ℕ), ((36 * a + 29 * b) % 139 = 122 ∧ [a, b].length = 2 ∧ 93 * a - 71 * b = 651266 ∧ b % 233 = 104 ∧ Nat.Prime a ∧ Nat.Prime b ∧ b - a = 132) → (b - a = 132 ∧ Nat.Prime a ∧ (36 * a + 29 * b) % 139 = 122) ∧ ([a, b].length = 2 ∧ 93 * a - 71 * b = 651266 ∧ b % 233 = 104 ∧ Nat.Prime b)) := by
  intros; tauto
