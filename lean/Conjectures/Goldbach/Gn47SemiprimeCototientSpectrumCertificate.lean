import Mathlib

theorem Conjectures.Goldbach.Gn47SemiprimeCototientSpectrumCertificate : (∀ (x y : ℕ), x < y → Even x → Even y → y - x = 144 → x % 48 = 0 → y % 72 = 0 → x + y = 720 → 240 < x → y < 480 → x < y ∧ Even x ∧ Even y ∧ y - x = 144 ∧ x % 48 = 0 ∧ y % 72 = 0 ∧ x + y = 720 ∧ 240 < x ∧ y < 480) := by
  intros
  simp_all only [and_self]
