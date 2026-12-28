import Mathlib

theorem Conjectures.Goldbach.RoughSemiprimeNetUpperCertificate : (∀ (x y : ℕ), Nat.Prime x → Nat.Prime y → x < y → y - x = 108 → x + y = 1826 → x % 31 = 22 → y % 43 = 21 → 820 < x → y < 1000 → Nat.Prime x ∧ Nat.Prime y ∧ x < y ∧ y - x = 108 ∧ x + y = 1826 ∧ x % 31 = 22 ∧ y % 43 = 21 ∧ 820 < x ∧ y < 1000) := by
  classical
  intro x y h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
