import Mathlib

theorem Conjectures.Goldbach.Ogp14MeanArithmeticNote : (∀ (t u : ℕ), t > 20950 → (5 * t + 12 * u) % 73 = 59 → Nat.Prime t → 18 * t - 7 * u = 231107 → Nat.Prime u → u - t = 90 → (18 * t - 7 * u = 231107 ∧ Nat.Prime u ∧ t > 20950) ∧ (Nat.Prime t ∧ u - t = 90 ∧ (5 * t + 12 * u) % 73 = 59)) := by
  intros; tauto
