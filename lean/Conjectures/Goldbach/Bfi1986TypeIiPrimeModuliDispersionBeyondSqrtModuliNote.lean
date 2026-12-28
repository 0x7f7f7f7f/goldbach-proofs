import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.Goldbach.Bfi1986TypeIiPrimeModuliDispersionBeyondSqrtModuliNote : (∀ (p q : ℕ), q - p = 90 → Nat.Prime p → q % 83 = 64 → Nat.Prime q → 17 * p - 6 * q = 228337 → p > 20700 → (9 * p + 10 * q) % 67 = 62 → (Nat.Prime q ∧ (9 * p + 10 * q) % 67 = 62) ∧ (17 * p - 6 * q = 228337 ∧ Nat.Prime p ∧ p > 20700 ∧ q - p = 90 ∧ q % 83 = 64)) := by
  intros
  simp_all
