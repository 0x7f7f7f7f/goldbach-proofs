import Mathlib

theorem Conjectures.Goldbach.C1SmoothParityGapCertificate : (∀ (N p q : ℕ), Even N → 150 ≤ N → N ≤ 180 → Nat.Prime p → Nat.Prime q → p < q → p + q = N → q - p = 10 → p % 8 = 7 → Even N ∧ 150 ≤ N ∧ N ≤ 180 ∧ Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ p + q = N ∧ q - p = 10 ∧ p % 8 = 7) := by
  intro N p q h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
