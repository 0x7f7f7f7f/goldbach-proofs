import Mathlib

theorem Conjectures.Goldbach.Gn15HereditaryRulersLavender : (∀ (y z : ℕ), (Nat.Prime y ∧ 153 * y - 131 * z = 824110 ∧ (66 * y + 59 * z) % 311 = 13 ∧ y - 0 = y ∧ y % 569 = 194 ∧ z - y = 144 ∧ Nat.Prime z) → (Nat.Prime y ∧ Nat.Prime z ∧ z - y = 144 ∧ y - 0 = y) ∧ (153 * y - 131 * z = 824110 ∧ y % 569 = 194 ∧ (66 * y + 59 * z) % 311 = 13)) := by
  intros; aesop
