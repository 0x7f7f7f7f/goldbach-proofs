import Mathlib

theorem Conjectures.Goldbach.RoughCompositeQuotientChargeCertificate : (∀ (x y : ℕ), Nat.Prime x → Nat.Prime y → x < y → y - x = 88 → x + y = 1314 → x % 17 = 1 → y % 29 = 5 → 580 < x → y < 730 → Nat.Prime x ∧ Nat.Prime y ∧ x < y ∧ y - x = 88 ∧ x + y = 1314 ∧ x % 17 = 1 ∧ y % 29 = 5 ∧ 580 < x ∧ y < 730) := by
  intro v1 v2 h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
