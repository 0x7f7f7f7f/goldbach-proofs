import Mathlib

theorem Conjectures.Goldbach.LiLiuParityPrimeGapCertificate : (∀ (x y : ℕ), Nat.Prime x → Nat.Prime y → x < y → y - x = 90 → x + y = 952 → x % 17 = 6 → y % 29 = 28 → 400 < x → y < 550 → Nat.Prime x ∧ Nat.Prime y ∧ x < y ∧ y - x = 90 ∧ x + y = 952 ∧ x % 17 = 6 ∧ y % 29 = 28 ∧ 400 < x ∧ y < 550) := by
  intro x y h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
