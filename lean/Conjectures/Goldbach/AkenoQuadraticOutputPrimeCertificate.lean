import Mathlib

theorem Conjectures.Goldbach.AkenoQuadraticOutputPrimeCertificate : (∀ (n N p : ℕ), 10 ≤ n → Nat.Prime (n ^ 2 + n + 41) → Even N → N = 2 * (n ^ 2 + n + 41) → Nat.Prime p → Nat.Prime (N - p) → p < N → Odd p → p % 4 = 1 → 10 ≤ n ∧ Nat.Prime (n ^ 2 + n + 41) ∧ Even N ∧ N = 2 * (n ^ 2 + n + 41) ∧ Nat.Prime p ∧ Nat.Prime (N - p) ∧ p < N ∧ Odd p ∧ p % 4 = 1) := by
  intro n N p hyp0 hyp1 hyp2 hyp3 hyp4 hyp5 hyp6 hyp7 hyp8
  exact ⟨hyp0,hyp1,hyp2,hyp3,hyp4,hyp5,hyp6,hyp7,hyp8⟩
