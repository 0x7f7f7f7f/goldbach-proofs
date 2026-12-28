import Mathlib

theorem Conjectures.Goldbach.FiniteCircleMixedPrimeSignedComplementCircleNote : (∀ (r s : ℕ), (Nat.Prime r ∧ Nat.Prime s ∧ s - r = 80 ∧ r > 20800 ∧ (11 * r + 4 * s) % 71 = 45 ∧ 6 * r + 17 * s = 482129) → 6 * r + 17 * s = 482129 ∧ s - r = 80 ∧ Nat.Prime r ∧ (11 * r + 4 * s) % 71 = 45 ∧ Nat.Prime s ∧ r > 20800) := by
  intros; tauto
