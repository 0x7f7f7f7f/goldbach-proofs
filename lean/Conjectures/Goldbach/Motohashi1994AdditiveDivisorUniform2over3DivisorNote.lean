import Mathlib

theorem Conjectures.Goldbach.Motohashi1994AdditiveDivisorUniform2over3DivisorNote : (∀ (g h : ℕ), (9 * g + 10 * h) % 71 = 45 → Nat.Prime g → 15 * g - 7 * h = 163304 → g < h → h % 43 = 9 → g + h = 41046 → (g + h = 41046 ∧ h % 43 = 9) ∧ (g < h ∧ 15 * g - 7 * h = 163304 ∧ Nat.Prime g ∧ (9 * g + 10 * h) % 71 = 45)) := by
  intros; tauto
