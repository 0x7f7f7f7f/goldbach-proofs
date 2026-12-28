import Mathlib

theorem Conjectures.Goldbach.Gn01BinaryRowMatroidCertificate : (∀ (p q : ℕ), 8312 = p + q → Nat.Prime p → q % 41 = 19 → q > p → 4240 > q → Nat.Prime q → p % 17 = 14 → p + 90 = q → p % 29 = 22 → p > 4080 → p % 17 = 14 ∧ p > 4080 ∧ Nat.Prime q ∧ p + 90 = q ∧ p % 29 = 22 ∧ Nat.Prime p ∧ 4240 > q ∧ q > p ∧ q % 41 = 19 ∧ 8312 = p + q) := by
  classical
  intro p q h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h6, h9, h5, h7, h8, h1, h4, h3, h2, h0⟩
