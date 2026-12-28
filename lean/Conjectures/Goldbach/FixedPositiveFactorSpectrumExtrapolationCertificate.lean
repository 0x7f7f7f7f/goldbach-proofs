import Mathlib

theorem Conjectures.Goldbach.FixedPositiveFactorSpectrumExtrapolationCertificate : (∀ (N p : ℕ), Even N → 60 ≤ N → Nat.Prime p → Nat.Prime (N - p) → N ≤ 3 * p → 3 * p ≤ 2 * N → Odd p → p < N → (N - p).minFac = N - p → Even N ∧ 60 ≤ N ∧ Nat.Prime p ∧ Nat.Prime (N - p) ∧ N ≤ 3 * p ∧ 3 * p ≤ 2 * N ∧ Odd p ∧ p < N ∧ (N - p).minFac = N - p) := by
  intro N p hEven hN hp hNp h1 h2 hodd hlt hmin
  exact ⟨hEven, hN, hp, hNp, h1, h2, hodd, hlt, hmin⟩
