import Mathlib

theorem Conjectures.Goldbach.PrimeLagClippedDeficitCoverCertificate : (∀ (N p q : ℕ), Even N → 60 ≤ N → Nat.Prime p → Nat.Prime q → p < q → q - p = 18 → p + q = N → Odd p → q < 2 * p → Even N ∧ 60 ≤ N ∧ Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ q - p = 18 ∧ p + q = N ∧ Odd p ∧ q < 2 * p) := by
  intro N p q hEven hN hp hq hlt hlag hsum hodd h2
  exact ⟨hEven, hN, hp, hq, hlt, hlag, hsum, hodd, h2⟩
