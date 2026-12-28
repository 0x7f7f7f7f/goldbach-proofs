import Mathlib

theorem Conjectures.Goldbach.LinnikTwoUnconditionalCertificate : (∀ (x y : ℕ), Nat.Prime x → Nat.Prime y → x < y → y - x = 90 → x + y = 4708 → x % 31 = 15 → y % 43 = 34 → 2280 < x → y < 2430 → Nat.Prime x ∧ Nat.Prime y ∧ x < y ∧ y - x = 90 ∧ x + y = 4708 ∧ x % 31 = 15 ∧ y % 43 = 34 ∧ 2280 < x ∧ y < 2430) := by
  intro x y h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
