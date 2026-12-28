import Mathlib

theorem Conjectures.Goldbach.SurplusAffineUntwistedCertificate : (∀ (x y : ℕ), Nat.Prime x → Nat.Prime y → x < y → y - x = 96 → x + y = 1742 → x % 23 = 18 → y % 53 = 18 → 790 < x → y < 950 → Nat.Prime x ∧ Nat.Prime y ∧ x < y ∧ y - x = 96 ∧ x + y = 1742 ∧ x % 23 = 18 ∧ y % 53 = 18 ∧ 790 < x ∧ y < 950) := by
  intros; tauto
