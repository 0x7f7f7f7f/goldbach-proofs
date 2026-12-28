import Mathlib

theorem Conjectures.Goldbach.FiniteCircleMixedPrimeSignedComplementCertificate : (∀ (N p q : ℕ), 64 ≤ N → N ≤ 128 → Even N → Nat.Prime p → Nat.Prime q → p < q → p + q = N → p % 8 = 7 → q - p = 6 → 64 ≤ N ∧ N ≤ 128 ∧ Even N ∧ Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ p + q = N ∧ p % 8 = 7 ∧ q - p = 6) := by
  intro N p q a b c d e f g h i
  exact ⟨a,b,c,d,e,f,g,h,i⟩
