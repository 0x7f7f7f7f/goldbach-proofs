import Mathlib

theorem Conjectures.Goldbach.RoughJointNetLowerCertificate : (∀ (x y : ℕ), Nat.Prime x → Nat.Prime y → x < y → y - x = 84 → x + y = 1402 → x % 17 = 13 → y % 29 = 18 → 630 < x → y < 770 → Nat.Prime x ∧ Nat.Prime y ∧ x < y ∧ y - x = 84 ∧ x + y = 1402 ∧ x % 17 = 13 ∧ y % 29 = 18 ∧ 630 < x ∧ y < 770) := by
  intro x y h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
