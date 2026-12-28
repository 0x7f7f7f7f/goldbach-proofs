import Mathlib

theorem Conjectures.Goldbach.FixedEvenDirectArithmeticSpectrumSmallSetCertificate : (∀ (x y : ℕ), y < 8620 → y - x = 96 → y % 41 = 28 → Nat.Prime x → x % 17 = 1 → x + y = 17098 → Nat.Prime y → 8480 < x → x < y → x % 29 = 4 → (x % 29 = 4 ∧ Nat.Prime x ∧ 8480 < x ∧ x < y) ∧ (x % 17 = 1 ∧ y - x = 96 ∧ y < 8620) ∧ (Nat.Prime y ∧ y % 41 = 28 ∧ x + y = 17098)) := by
  intros; tauto
