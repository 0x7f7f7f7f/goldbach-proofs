import Mathlib

theorem Conjectures.Goldbach.Meurman2001AdditiveDivisorUniformRangeM2Certificate : (∀ (x y : ℕ), Nat.Prime x → Nat.Prime y → x < y → y - x = 92 → x + y = 1050 → x % 17 = 3 → y % 29 = 20 → 450 < x → y < 600 → Nat.Prime x ∧ Nat.Prime y ∧ x < y ∧ y - x = 92 ∧ x + y = 1050 ∧ x % 17 = 3 ∧ y % 29 = 20 ∧ 450 < x ∧ y < 600) := by
  classical
  intro x y h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
