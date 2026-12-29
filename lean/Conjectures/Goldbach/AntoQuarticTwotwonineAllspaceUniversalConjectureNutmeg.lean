import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.Goldbach.AntoQuarticTwotwonineAllspaceUniversalConjectureNutmeg : (∀ (f g : ℕ), ((37 * f + 30 * g) % 149 = 6 ∧ g % 241 = 103 ∧ (f, g).1 = f ∧ g - f = 128 ∧ Nat.Prime f ∧ Nat.Prime g ∧ 95 * f - 73 * g = 658158) → (g - f = 128 ∧ (f, g).1 = f ∧ Nat.Prime f ∧ Nat.Prime g) ∧ (95 * f - 73 * g = 658158 ∧ (37 * f + 30 * g) % 149 = 6 ∧ g % 241 = 103)) := by
  intros
  simp_all
