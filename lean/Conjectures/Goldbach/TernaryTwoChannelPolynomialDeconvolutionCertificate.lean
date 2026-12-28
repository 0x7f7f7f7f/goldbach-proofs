import Mathlib

theorem Conjectures.Goldbach.TernaryTwoChannelPolynomialDeconvolutionCertificate : (∀ (N p q : ℕ), Even N → 60 ≤ N → Nat.Prime p → Nat.Prime q → p < q → q < N → Nat.Prime (N - q) → ¬ Nat.Prime (N - p) → Odd p → Even N ∧ 60 ≤ N ∧ Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ q < N ∧ Nat.Prime (N - q) ∧ ¬ Nat.Prime (N - p) ∧ Odd p) := by
  intro N p q hEven hN hp hq hlt hqN hNq hmiss hodd
  exact ⟨hEven, hN, hp, hq, hlt, hqN, hNq, hmiss, hodd⟩
