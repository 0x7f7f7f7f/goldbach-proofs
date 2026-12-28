import Mathlib

theorem Conjectures.Goldbach.B22SeparatedInteriorOffsetsExceptionalCertificate : (∀ (x y : ℕ), Nat.Prime x → Nat.Prime y → x < y → y - x = 96 → x + y = 1018 → x % 17 = 2 → y % 29 = 6 → 430 < x → y < 590 → Nat.Prime x ∧ Nat.Prime y ∧ x < y ∧ y - x = 96 ∧ x + y = 1018 ∧ x % 17 = 2 ∧ y % 29 = 6 ∧ 430 < x ∧ y < 590) := by
  intro x y h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
