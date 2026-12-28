import Mathlib

theorem Conjectures.Goldbach.NtqQuadFixedCertificate : (∀ (p q : ℕ), Nat.Prime p → Nat.Prime q → q = p + 18 → 160 ≤ p → q ≤ 181 → Odd p → p % 8 = 3 → q % 9 = 1 → p + q = 344 → Nat.Prime p ∧ Nat.Prime q ∧ q = p + 18 ∧ 160 ≤ p ∧ q ≤ 181 ∧ Odd p ∧ p % 8 = 3 ∧ q % 9 = 1 ∧ p + q = 344) := by
  intro p q h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
