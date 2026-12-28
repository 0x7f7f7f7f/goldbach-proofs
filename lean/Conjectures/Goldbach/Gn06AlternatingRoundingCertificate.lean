import Mathlib

theorem Conjectures.Goldbach.Gn06AlternatingRoundingCertificate : (∀ (p q : ℕ), Nat.Prime p → Nat.Prime q → q = p + 12 → 180 ≤ p → q ≤ 193 → Odd p → p % 8 = 5 → q % 9 = 4 → p + q = 374 → Nat.Prime p ∧ Nat.Prime q ∧ q = p + 12 ∧ 180 ≤ p ∧ q ≤ 193 ∧ Odd p ∧ p % 8 = 5 ∧ q % 9 = 4 ∧ p + q = 374) := by
  intro p q h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
