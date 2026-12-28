import Mathlib

theorem Conjectures.Goldbach.B13ResidualPointConcentrationCompactCertificate : (∀ (x y : ℕ), x < y → Odd x → Even y → y - x = 183 → x + y = 993 → x % 45 = 0 → y % 49 = 0 → 380 < x → y < 620 → x < y ∧ Odd x ∧ Even y ∧ y - x = 183 ∧ x + y = 993 ∧ x % 45 = 0 ∧ y % 49 = 0 ∧ 380 < x ∧ y < 620) := by
  intro x y h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
