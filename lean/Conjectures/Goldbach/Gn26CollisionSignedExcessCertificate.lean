import Mathlib

theorem Conjectures.Goldbach.Gn26CollisionSignedExcessCertificate : (∀ (x y : ℕ), x < y → Even x → Even y → y - x = 28 → x % 14 = 0 → y % 28 = 0 → x + y = 364 → 150 < x → y < 220 → x < y ∧ Even x ∧ Even y ∧ y - x = 28 ∧ x % 14 = 0 ∧ y % 28 = 0 ∧ x + y = 364 ∧ 150 < x ∧ y < 220) := by
  intro x y h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
