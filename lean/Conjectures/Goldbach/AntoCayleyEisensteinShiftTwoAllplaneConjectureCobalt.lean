import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.Goldbach.AntoCayleyEisensteinShiftTwoAllplaneConjectureCobalt : (∀ (f g : ℕ), (f * 1 = f ∧ g % 191 = 139 ∧ g - f = 120 ∧ Nat.Prime f ∧ Nat.Prime g ∧ (31 * f + 24 * g) % 109 = 47 ∧ 83 * f - 61 * g = 623398) → (31 * f + 24 * g) % 109 = 47 ∧ Nat.Prime f ∧ Nat.Prime g ∧ 83 * f - 61 * g = 623398 ∧ g - f = 120 ∧ g % 191 = 139 ∧ f * 1 = f) := by
  intros
  simp_all
