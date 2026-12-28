import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.Goldbach.AntQneg11QuadrantTernaryConjectureDisjunctionGate : (∀ (f g : ℕ), f > 22689 → Nat.Prime f → g - f = 114 → 25 * f - 12 * g = 294239 → Nat.Prime g → (21 * f + 5 * g) % 131 = 57 → (Nat.Prime f ∨ Nat.Prime g) ∧ 25 * f - 12 * g = 294239 ∧ Nat.Prime g ∧ f > 22689 ∧ (21 * f + 5 * g) % 131 = 57 ∧ g - f = 114) := by
  intros
  simp_all
