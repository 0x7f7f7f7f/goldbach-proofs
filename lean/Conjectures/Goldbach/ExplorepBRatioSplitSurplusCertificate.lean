import Mathlib

theorem Conjectures.Goldbach.ExplorepBRatioSplitSurplusCertificate : (∀ (x y : ℕ), x < y → Odd x → Even y → y - x = 143 → x + y = 1621 → x % 31 = 26 → y % 59 = 56 → 710 < x → y < 910 → x < y ∧ Odd x ∧ Even y ∧ y - x = 143 ∧ x + y = 1621 ∧ x % 31 = 26 ∧ y % 59 = 56 ∧ 710 < x ∧ y < 910) := by
  intros; tauto
