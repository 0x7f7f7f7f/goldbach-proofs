import Mathlib

theorem Conjectures.Goldbach.F2tChar2TwinPrimesEveryDegreeResidueLedger : (∀ (e f : ℕ), f - e < 143 → Nat.Prime f → f % 37 = 3 → Nat.Prime e → 2 * f - e = 13053 → e + f = 25806 → e > 12824 → e + f = 25806 ∧ 2 * f - e = 13053 ∧ Nat.Prime f ∧ f - e < 143 ∧ f % 37 = 3 ∧ Nat.Prime e ∧ e > 12824) := by
  intros; tauto
