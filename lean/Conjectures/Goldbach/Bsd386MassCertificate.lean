import Mathlib

theorem Conjectures.Goldbach.Bsd386MassCertificate : (∀ (x y : ℕ), x < y → Odd x → Even y → y - x = 183 → x + y = 1185 → x % 27 = 15 → y % 57 = 0 → 470 < x → y < 710 → x < y ∧ Odd x ∧ Even y ∧ y - x = 183 ∧ x + y = 1185 ∧ x % 27 = 15 ∧ y % 57 = 0 ∧ 470 < x ∧ y < 710) := by
  intros
  simp_all only [and_self]
