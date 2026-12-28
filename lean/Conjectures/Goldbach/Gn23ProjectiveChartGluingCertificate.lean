import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.Goldbach.Gn23ProjectiveChartGluingCertificate : (∀ (w z : ℕ), w + z = 24702 → Nat.Prime w → w > 12300 → z > w → z % 13 = 3 → Nat.Prime z → w % 23 = 18 → z - w = 56 → z % 41 = 38 → (w > 12300 ∧ z > w ∧ w % 23 = 18 ∧ Nat.Prime w ∧ z % 13 = 3) ∧ (w + z = 24702 ∧ Nat.Prime z ∧ z % 41 = 38 ∧ z - w = 56)) := by
  intros
  simp_all
