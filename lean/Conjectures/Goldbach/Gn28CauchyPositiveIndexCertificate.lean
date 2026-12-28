import Mathlib

theorem Conjectures.Goldbach.Gn28CauchyPositiveIndexCertificate : (∀ (x y : ℕ), x < y → Even x → Odd y → y - x = 33 → x % 14 = 0 → y % 17 = 0 → x + y = 341 → 120 < x → y < 210 → x < y ∧ Even x ∧ Odd y ∧ y - x = 33 ∧ x % 14 = 0 ∧ y % 17 = 0 ∧ x + y = 341 ∧ 120 < x ∧ y < 210) := by
  intro x y h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
