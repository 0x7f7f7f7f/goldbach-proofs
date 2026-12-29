import Mathlib

theorem Conjectures.Goldbach.AntoQuarticTwotwonineAllspaceUniversalConjectureViolet : (∀ (f g : ℕ), (Nat.Prime g ∧ g % 163 = 146 ∧ Nat.Prime f ∧ max f f = f ∧ 77 * f - 55 * g = 608564 ∧ (28 * f + 21 * g) % 97 = 47 ∧ g - f = 102) → (28 * f + 21 * g) % 97 = 47 ∧ g - f = 102 ∧ g % 163 = 146 ∧ Nat.Prime f ∧ max f f = f ∧ Nat.Prime g ∧ 77 * f - 55 * g = 608564) := by
  intros; tauto
