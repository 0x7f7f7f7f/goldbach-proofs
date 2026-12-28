import Mathlib

theorem Conjectures.Goldbach.Gn29GapPrefixCertificate : (∀ (x y : ℕ), x < y → Even x → Even y → y - x = 48 → x % 12 = 0 → y % 18 = 0 → x + y = 456 → 180 < x → y < 280 → x < y ∧ Even x ∧ Even y ∧ y - x = 48 ∧ x % 12 = 0 ∧ y % 18 = 0 ∧ x + y = 456 ∧ 180 < x ∧ y < 280) := by
  intro x y h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
