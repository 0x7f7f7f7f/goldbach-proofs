import Mathlib

theorem Conjectures.Goldbach.FixedEvenReflectedBalancedSemiprimeWindowCapWindowNote : (∀ (x y : ℕ), y % 103 = 2 → 19 * x - 8 * y = 234995 → Nat.Prime y → x > 21350 → Nat.Prime x → (6 * x + 13 * y) % 83 = 32 → y - x = 96 → y - x = 96 ∧ (6 * x + 13 * y) % 83 = 32 ∧ Nat.Prime x ∧ y % 103 = 2 ∧ 19 * x - 8 * y = 234995 ∧ Nat.Prime y ∧ x > 21350) := by
  intros; tauto
