import Mathlib

theorem Conjectures.Goldbach.LiLiuWindowNegativeTailFloorCertificate : (∀ (r N p q : ℕ), 7 ≤ r → N ≤ 2 * r ^ 2 → 60 ≤ N → Even N → Nat.Prime p → Nat.Prime q → p < q → p + q = N → p % r = 5 → 7 ≤ r ∧ N ≤ 2 * r ^ 2 ∧ 60 ≤ N ∧ Even N ∧ Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ p + q = N ∧ p % r = 5) := by
  intro r N p q h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
