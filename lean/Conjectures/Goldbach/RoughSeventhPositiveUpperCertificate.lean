import Mathlib

theorem Conjectures.Goldbach.RoughSeventhPositiveUpperCertificate : (∀ (x y : ℕ), Nat.Prime x → Nat.Prime y → x < y → y - x = 96 → x + y = 1498 → x % 17 = 4 → y % 29 = 14 → 670 < x → y < 830 → Nat.Prime x ∧ Nat.Prime y ∧ x < y ∧ y - x = 96 ∧ x + y = 1498 ∧ x % 17 = 4 ∧ y % 29 = 14 ∧ 670 < x ∧ y < 830) := by
  classical
  intro x y h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
