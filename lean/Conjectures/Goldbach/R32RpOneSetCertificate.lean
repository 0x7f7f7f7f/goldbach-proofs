import Mathlib

theorem Conjectures.Goldbach.R32RpOneSetCertificate : (∀ (N p q : ℕ), 60 ≤ N → Even N → Nat.Prime p → Nat.Prime q → p < q → p + q = N → q - p ≤ 32 → Odd p → N < 3 * p → 60 ≤ N ∧ Even N ∧ Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ p + q = N ∧ q - p ≤ 32 ∧ Odd p ∧ N < 3 * p) := by
  intro N p q h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
