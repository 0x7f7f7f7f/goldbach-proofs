import Mathlib

theorem Conjectures.Goldbach.Wave15PositiveCertificate : (∀ (x y : ℕ), x < y → Even x → Even y → y - x = 240 → x + y = 960 → x % 72 = 0 → y % 120 = 0 → 320 < x → y < 650 → x < y ∧ Even x ∧ Even y ∧ y - x = 240 ∧ x + y = 960 ∧ x % 72 = 0 ∧ y % 120 = 0 ∧ 320 < x ∧ y < 650) := by
  intro x y h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
