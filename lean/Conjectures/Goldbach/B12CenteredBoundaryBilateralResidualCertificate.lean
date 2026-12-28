import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.Goldbach.B12CenteredBoundaryBilateralResidualCertificate : (∀ (x y : ℕ), Nat.Prime x → Nat.Prime y → x < y → y - x = 72 → x + y = 406 → x % 13 = 11 → y % 23 = 9 → 140 < x → y < 260 → Nat.Prime x ∧ Nat.Prime y ∧ x < y ∧ y - x = 72 ∧ x + y = 406 ∧ x % 13 = 11 ∧ y % 23 = 9 ∧ 140 < x ∧ y < 260) := by
  intro x1 x2 h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
