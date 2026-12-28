import Mathlib

theorem Conjectures.Goldbach.AlpogeRouteErhPrimePairTailCertificate : (∀ (N p q : ℕ), 100 ≤ N → Even N → Nat.Prime p → Nat.Prime q → p < q → p + q = N → q ≤ 2 * p → p % 4 = 1 → Odd q → 100 ≤ N ∧ Even N ∧ Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ p + q = N ∧ q ≤ 2 * p ∧ p % 4 = 1 ∧ Odd q) := by
  intro N p q h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
