import Mathlib

theorem Conjectures.Goldbach.FixedEvenReflectedBalancedSemiprimeWindowCapCertificate : (∀ (N p q : ℕ), Even N → 100 ≤ N → N ≤ 140 → Nat.Prime p → Nat.Prime q → p < q → p + q = N → q - p = 2 → p % 8 = 3 → Even N ∧ 100 ≤ N ∧ N ≤ 140 ∧ Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ p + q = N ∧ q - p = 2 ∧ p % 8 = 3) := by
  intro N p q h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
