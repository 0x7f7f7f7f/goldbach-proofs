import Mathlib

theorem Conjectures.Goldbach.Gn27AnchoredAdditiveCompletionCertificate : (∀ (x y : ℕ), x < y → Even x → Odd y → y - x = 27 → x % 14 = 0 → y % 13 = 0 → x + y = 363 → 140 < x → y < 220 → x < y ∧ Even x ∧ Odd y ∧ y - x = 27 ∧ x % 14 = 0 ∧ y % 13 = 0 ∧ x + y = 363 ∧ 140 < x ∧ y < 220) := by
  intros
  simp_all only [and_self]
