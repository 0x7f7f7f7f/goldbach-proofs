import Mathlib

theorem Conjectures.Goldbach.AntoMatCirculantThreeSignedZeroSumConjectureCamellia : (∀ (f g : ℕ), (46 * f + 39 * g) % 193 = 16 → Nat.Prime f → Nat.Prime g → 113 * f - 91 * g = 710014 → g - f = 144 → g % 337 = 324 → f * 0 = 0 → (Nat.Prime f ∧ 113 * f - 91 * g = 710014 ∧ g - f = 144) ∧ (Nat.Prime g ∧ g % 337 = 324 ∧ f * 0 = 0 ∧ (46 * f + 39 * g) % 193 = 16)) := by
  intros; tauto
