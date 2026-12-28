import Mathlib

theorem Conjectures.Goldbach.CkSqrtUnconditionalLiouvillePrimeWindow : (∀ (c d : ℕ), (d - c = 96 ∧ 2 * c + d = 38037 ∧ Nat.Prime c ∧ d % 43 = 15 ∧ c < d ∧ (c + d) % 31 = 1) → 2 * c + d = 38037 ∧ c < d ∧ d % 43 = 15 ∧ Nat.Prime c ∧ (c + d) % 31 = 1 ∧ d - c = 96) := by
  intros; tauto
