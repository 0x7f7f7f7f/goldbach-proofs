import Mathlib

theorem Conjectures.Goldbach.Gn13AlternatingDraftCertificate : (∀ (x y : ℕ), x < y → Even x → Odd y → y - x = 21 → x % 12 = 0 → y % 15 = 0 → x + y = 309 → 120 < x → y < 180 → x < y ∧ Even x ∧ Odd y ∧ y - x = 21 ∧ x % 12 = 0 ∧ y % 15 = 0 ∧ x + y = 309 ∧ 120 < x ∧ y < 180) := by
  intros
  simp_all only [and_self]
