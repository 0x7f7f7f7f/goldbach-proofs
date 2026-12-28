import Mathlib

theorem Conjectures.Goldbach.B12SecondaryVaughanBilateralVaughanBundle : (∀ (c d : ℕ), ((4 * c + 7 * d) % 59 = 2 ∧ Nat.Prime d ∧ 9 * c - 4 * d = 90227 ∧ Nat.Prime c ∧ c > 18030 ∧ c % 71 = 14 ∧ d - c = 92) → (d - c = 92 ∧ c > 18030 ∧ Nat.Prime c) ∧ (c % 71 = 14 ∧ Nat.Prime d ∧ (4 * c + 7 * d) % 59 = 2 ∧ 9 * c - 4 * d = 90227)) := by
  intros; tauto
