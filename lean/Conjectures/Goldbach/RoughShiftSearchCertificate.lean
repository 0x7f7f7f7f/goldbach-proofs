import Mathlib

theorem Conjectures.Goldbach.RoughShiftSearchCertificate : (∀ (x y : ℕ), x < y → Odd x → Even y → y - x = 139 → x + y = 1405 → x % 31 = 13 → y % 59 = 5 → 600 < x → y < 800 → x < y ∧ Odd x ∧ Even y ∧ y - x = 139 ∧ x + y = 1405 ∧ x % 31 = 13 ∧ y % 59 = 5 ∧ 600 < x ∧ y < 800) := by
  intro x y h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
