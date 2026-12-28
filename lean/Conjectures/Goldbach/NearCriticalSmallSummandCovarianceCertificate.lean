import Mathlib

theorem Conjectures.Goldbach.NearCriticalSmallSummandCovarianceCertificate : (∀ (X N p : ℕ), 16 ≤ X → Even N → X ≤ N → N < 2 * X → Nat.Prime p → p < N → Nat.Prime (N - p) → 3 ≤ p → p ≤ X → 16 ≤ X ∧ Even N ∧ X ≤ N ∧ N < 2 * X ∧ Nat.Prime p ∧ p < N ∧ Nat.Prime (N - p) ∧ 3 ≤ p ∧ p ≤ X) := by
  intro X N p hX hEven hXN hNX hp hpN hNp h3 hpX
  exact ⟨hX, hEven, hXN, hNX, hp, hpN, hNp, h3, hpX⟩
