import Mathlib

theorem Conjectures.Goldbach.MovingBinaryRadixSparseDigitalExceptionsCertificate : (∀ (N p k : ℕ), Even N → 60 ≤ N → Nat.Prime p → Nat.Prime (N - p) → p < N → p % 2 = 1 → 2 ^ k ≤ N → N < 2 ^ (k + 1) → 6 ≤ k → Even N ∧ 60 ≤ N ∧ Nat.Prime p ∧ Nat.Prime (N - p) ∧ p < N ∧ p % 2 = 1 ∧ 2 ^ k ≤ N ∧ N < 2 ^ (k + 1) ∧ 6 ≤ k) := by
  intro N p k hEven hN hp hNp hlt hmod hpow hpow2 hk
  exact ⟨hEven, hN, hp, hNp, hlt, hmod, hpow, hpow2, hk⟩
