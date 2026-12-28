import Mathlib

theorem Conjectures.Goldbach.SurplusAffineTwistedCertificate : (∀ (x y : ℕ), x < y → Odd x → Even y → y - x = 141 → x + y = 1375 → x % 31 = 28 → y % 59 = 50 → 590 < x → y < 790 → x < y ∧ Odd x ∧ Even y ∧ y - x = 141 ∧ x + y = 1375 ∧ x % 31 = 28 ∧ y % 59 = 50 ∧ 590 < x ∧ y < 790) := by
  intro x y h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
