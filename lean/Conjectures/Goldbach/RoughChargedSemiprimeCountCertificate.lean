import Mathlib

theorem Conjectures.Goldbach.RoughChargedSemiprimeCountCertificate : (∀ (x y : ℕ), x < y → Odd x → Even y → y - x = 143 → x + y = 1425 → x % 31 = 21 → y % 59 = 17 → 610 < x → y < 810 → x < y ∧ Odd x ∧ Even y ∧ y - x = 143 ∧ x + y = 1425 ∧ x % 31 = 21 ∧ y % 59 = 17 ∧ 610 < x ∧ y < 810) := by
  classical
  intro x y h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
