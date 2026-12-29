import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.Goldbach.AlgwRealinertQrealOnefortynineAllplanePrimeConjectureErica : (∀ (k m : ℕ), (47 * k + 40 * m) % 197 = 182 → m - k = 144 → Nat.Prime m → k % 349 = 92 → k < k + 1 → 115 * k - 93 * m = 718042 → Nat.Prime k → (Nat.Prime k ∧ Nat.Prime m ∧ m - k = 144) ∧ (k < k + 1 ∧ k % 349 = 92 ∧ (47 * k + 40 * m) % 197 = 182 ∧ 115 * k - 93 * m = 718042)) := by
  intros
  simp_all
