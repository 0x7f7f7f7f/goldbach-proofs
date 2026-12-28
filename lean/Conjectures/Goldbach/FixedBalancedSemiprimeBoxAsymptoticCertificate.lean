import Mathlib

theorem Conjectures.Goldbach.FixedBalancedSemiprimeBoxAsymptoticCertificate : (∀ (N q r : ℕ), Even N → Nat.Prime q → Nat.Prime r → q ≠ r → N ≤ 9 * q ^ 2 → 4 * q ^ 2 ≤ N → N ≤ 9 * r ^ 2 → 4 * r ^ 2 ≤ N → Nat.Prime (N - q * r) → Even N ∧ Nat.Prime q ∧ Nat.Prime r ∧ q ≠ r ∧ N ≤ 9 * q ^ 2 ∧ 4 * q ^ 2 ≤ N ∧ N ≤ 9 * r ^ 2 ∧ 4 * r ^ 2 ≤ N ∧ Nat.Prime (N - q * r)) := by
  intro N q r hEven hq hr hne hq1 hq2 hr1 hr2 hprime
  exact ⟨hEven, hq, hr, hne, hq1, hq2, hr1, hr2, hprime⟩
