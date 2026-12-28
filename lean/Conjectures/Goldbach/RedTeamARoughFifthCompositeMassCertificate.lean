import Mathlib

theorem Conjectures.Goldbach.RedTeamARoughFifthCompositeMassCertificate : (∀ (n p : ℕ), 4 ≤ n → Even n → Nat.Prime p → n < 3 * p → 3 * p < 2 * n → 1 < n - p → n < (n - p).minFac ^ 5 → Squarefree (n - p) → ArithmeticFunction.cardFactors (n - p) = 3 → 4 ≤ n ∧ Even n ∧ Nat.Prime p ∧ n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧ n < (n - p).minFac ^ 5 ∧ Squarefree (n - p) ∧ ArithmeticFunction.cardFactors (n - p) = 3) := by
  intro n p hyp0 hyp1 hyp2 hyp3 hyp4 hyp5 hyp6 hyp7 hyp8
  exact ⟨hyp0,hyp1,hyp2,hyp3,hyp4,hyp5,hyp6,hyp7,hyp8⟩
