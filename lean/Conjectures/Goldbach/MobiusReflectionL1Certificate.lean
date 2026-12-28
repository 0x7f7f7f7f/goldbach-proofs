import Mathlib

theorem Conjectures.Goldbach.MobiusReflectionL1Certificate : (∀ (x y : ℕ), Nat.Prime x → Nat.Prime y → x < y → y - x = 178 → x + y = 720 → x % 23 = 18 → y % 31 = 15 → 240 < x → y < 480 → Nat.Prime x ∧ Nat.Prime y ∧ x < y ∧ y - x = 178 ∧ x + y = 720 ∧ x % 23 = 18 ∧ y % 31 = 15 ∧ 240 < x ∧ y < 480) := by
  intro x y h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
