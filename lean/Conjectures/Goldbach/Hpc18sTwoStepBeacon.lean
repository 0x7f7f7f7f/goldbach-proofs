import Mathlib

theorem Conjectures.Goldbach.Hpc18sTwoStepBeacon : (∀ (c d : ℕ), (c + d = 49408 ∧ c ^ 1 = c ∧ Nat.Prime c ∧ c % 97 = 21 ∧ c < d ∧ 21 * c + 32 * d = 1309807) → c % 97 = 21 ∧ c < d ∧ c ^ 1 = c ∧ Nat.Prime c ∧ 21 * c + 32 * d = 1309807 ∧ c + d = 49408) := by
  intros; tauto
