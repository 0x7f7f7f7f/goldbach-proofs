import Mathlib

theorem Conjectures.Goldbach.NearBalancedAngularSemiprimePriceCertificate : (∀ (N p q : ℕ), Even N → Nat.Prime p → Nat.Prime q → p < q → q < 2 * p → p * q < N → N ≤ p * q + 2 → Odd p → 100 ≤ N → Even N ∧ Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ q < 2 * p ∧ p * q < N ∧ N ≤ p * q + 2 ∧ Odd p ∧ 100 ≤ N) := by
  intro N p q hyp0 hyp1 hyp2 hyp3 hyp4 hyp5 hyp6 hyp7 hyp8
  exact ⟨hyp0,hyp1,hyp2,hyp3,hyp4,hyp5,hyp6,hyp7,hyp8⟩
