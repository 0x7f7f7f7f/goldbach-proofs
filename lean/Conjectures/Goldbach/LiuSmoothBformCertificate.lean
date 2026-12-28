import Mathlib

theorem Conjectures.Goldbach.LiuSmoothBformCertificate : (∀ (x y n : ℕ), Nat.Prime x → Nat.Prime y → x < y → n = x * y → 800 ≤ n → n ≤ 1000 → Odd n → y - x = 2 → x % 6 = 5 → Nat.Prime x ∧ Nat.Prime y ∧ x < y ∧ n = x * y ∧ 800 ≤ n ∧ n ≤ 1000 ∧ Odd n ∧ y - x = 2 ∧ x % 6 = 5) := by
  intro x y n h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
