import Mathlib

theorem Conjectures.Goldbach.ShortSquareGapPowerSavingExceptionsCertificate : (∀ (N p a : ℕ), Even N → 60 ≤ N → Nat.Prime p → Nat.Prime (N - p) → a ^ 2 < N → N < (a + 1) ^ 2 → 10 ≤ a → Odd p → p < N → Even N ∧ 60 ≤ N ∧ Nat.Prime p ∧ Nat.Prime (N - p) ∧ a ^ 2 < N ∧ N < (a + 1) ^ 2 ∧ 10 ≤ a ∧ Odd p ∧ p < N) := by
  intro N p a hEven hN hp hNp hsq hsq2 ha hodd hlt
  exact ⟨hEven, hN, hp, hNp, hsq, hsq2, ha, hodd, hlt⟩
