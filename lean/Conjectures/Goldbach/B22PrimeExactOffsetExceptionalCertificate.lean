import Mathlib

theorem Conjectures.Goldbach.B22PrimeExactOffsetExceptionalCertificate : (∀ (u v : ℕ), u > 6580 → Nat.Prime v → u % 29 = 24 → 6720 > v → Nat.Prime u → v % 13 = 9 → v > u → 13298 = u + v → v % 13 = 9 ∧ Nat.Prime u ∧ 13298 = u + v ∧ 6720 > v ∧ v > u ∧ u > 6580 ∧ Nat.Prime v ∧ u % 29 = 24) := by
  intros
  simp_all only [and_self]
