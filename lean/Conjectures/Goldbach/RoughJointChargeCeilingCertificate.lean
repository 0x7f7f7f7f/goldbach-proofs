import Mathlib

theorem Conjectures.Goldbach.RoughJointChargeCeilingCertificate : (∀ (x y : ℕ), Nat.Prime x → Nat.Prime y → x < y → y - x = 88 → x + y = 1734 → x % 31 = 17 → y % 43 = 8 → 790 < x → y < 950 → Nat.Prime x ∧ Nat.Prime y ∧ x < y ∧ y - x = 88 ∧ x + y = 1734 ∧ x % 31 = 17 ∧ y % 43 = 8 ∧ 790 < x ∧ y < 950) := by
  intro x y h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
