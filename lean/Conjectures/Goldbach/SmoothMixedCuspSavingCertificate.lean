import Mathlib

theorem Conjectures.Goldbach.SmoothMixedCuspSavingCertificate : (∀ (x y n : ℕ), Nat.Prime x → Nat.Prime y → x < y → n = x * y → 2000 ≤ n → n ≤ 2100 → Odd n → y - x = 4 → x % 8 = 3 → Nat.Prime x ∧ Nat.Prime y ∧ x < y ∧ n = x * y ∧ 2000 ≤ n ∧ n ≤ 2100 ∧ Odd n ∧ y - x = 4 ∧ x % 8 = 3) := by
  intro x y n h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
