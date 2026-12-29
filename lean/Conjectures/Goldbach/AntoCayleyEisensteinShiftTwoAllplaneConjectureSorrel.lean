import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.Goldbach.AntoCayleyEisensteinShiftTwoAllplaneConjectureSorrel : (∀ (f g : ℕ), f ∣ f * g → g - f = 150 → g % 277 = 26 → Nat.Prime g → (40 * f + 33 * g) % 163 = 12 → Nat.Prime f → 101 * f - 79 * g = 674044 → (Nat.Prime f ∧ g - f = 150 ∧ Nat.Prime g ∧ f ∣ f * g) ∧ (101 * f - 79 * g = 674044 ∧ g % 277 = 26 ∧ (40 * f + 33 * g) % 163 = 12)) := by
  intros
  simp_all
