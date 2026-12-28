import Mathlib

theorem Conjectures.Goldbach.Gn32PrimeMidpointMaximumCertificate : (∀ (x y : ℕ), x < y → Even x → Even y → y - x = 84 → x % 21 = 0 → y % 24 = 0 → x + y = 588 → 250 < x → y < 340 → x < y ∧ Even x ∧ Even y ∧ y - x = 84 ∧ x % 21 = 0 ∧ y % 24 = 0 ∧ x + y = 588 ∧ 250 < x ∧ y < 340) := by
  intro x y h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
