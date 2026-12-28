import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.Goldbach.GmxWideModulusCollisionCertificate : (∀ (p q : ℕ), (p % 29 = 5 ∧ q < 8760 ∧ Nat.Prime q ∧ q % 41 = 4 ∧ Nat.Prime p ∧ 17384 = p + q ∧ 8620 < p ∧ q - p = 90) → q - p = 90 ∧ 8620 < p ∧ Nat.Prime p ∧ p % 29 = 5 ∧ q < 8760 ∧ Nat.Prime q ∧ q % 41 = 4 ∧ 17384 = p + q) := by
  intros
  simp_all
