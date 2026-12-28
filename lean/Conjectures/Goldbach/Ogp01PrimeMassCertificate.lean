import Mathlib

theorem Conjectures.Goldbach.Ogp01PrimeMassCertificate : (∀ (p q : ℕ), Nat.Prime p → Nat.Prime q → q = p + 6 → 100 ≤ p → q < 128 → Odd p → p % 5 = 1 → q % 4 = 3 → p + q = 208 → Nat.Prime p ∧ Nat.Prime q ∧ q = p + 6 ∧ 100 ≤ p ∧ q < 128 ∧ Odd p ∧ p % 5 = 1 ∧ q % 4 = 3 ∧ p + q = 208) := by
  intro p q h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
