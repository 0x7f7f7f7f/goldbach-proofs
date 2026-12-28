import Mathlib

theorem Conjectures.Goldbach.B22OtherEvenInteriorExceptionalCertificate : (∀ (x y : ℕ), x < y → Odd x → Odd y → y - x = 180 → x + y = 1062 → x % 63 = 0 → y % 69 = 0 → 410 < x → y < 660 → x < y ∧ Odd x ∧ Odd y ∧ y - x = 180 ∧ x + y = 1062 ∧ x % 63 = 0 ∧ y % 69 = 0 ∧ 410 < x ∧ y < 660) := by
  intro x y h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
