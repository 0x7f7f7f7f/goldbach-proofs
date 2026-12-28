import Mathlib

theorem Conjectures.Goldbach.AgocImagQnegFortysevenAllplanePrimeIffConjectureCertificate : (∀ (x y : ℕ), x < y → Odd x → Odd y → y - x = 210 → x + y = 840 → x % 45 = 0 → y % 105 = 0 → 290 < x → y < 560 → x < y ∧ Odd x ∧ Odd y ∧ y - x = 210 ∧ x + y = 840 ∧ x % 45 = 0 ∧ y % 105 = 0 ∧ 290 < x ∧ y < 560) := by
  intro x y h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
