import Mathlib

theorem Conjectures.Goldbach.FixedEvenCenteredJordanPairLimitAtOneCertificate : (∀ (x y : ℕ), x < y → Odd x → Even y → y - x = 143 → x + y = 1785 → x % 31 = 15 → y % 59 = 20 → 790 < x → y < 990 → x < y ∧ Odd x ∧ Even y ∧ y - x = 143 ∧ x + y = 1785 ∧ x % 31 = 15 ∧ y % 59 = 20 ∧ 790 < x ∧ y < 990) := by
  classical
  intro x y h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
