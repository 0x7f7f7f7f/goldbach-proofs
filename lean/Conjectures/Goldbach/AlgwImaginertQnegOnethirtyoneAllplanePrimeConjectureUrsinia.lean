import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.Goldbach.AlgwImaginertQnegOnethirtyoneAllplanePrimeConjectureUrsinia : (∀ (k m : ℕ), (41 * k + 34 * m) % 167 = 53 → m - k = 136 → Nat.Prime m → Nat.Prime k → k + k = 2 * k → 103 * k - 81 * m = 682666 → k % 283 = 118 → (Nat.Prime k ∧ k + k = 2 * k ∧ Nat.Prime m) ∧ (m - k = 136 ∧ (41 * k + 34 * m) % 167 = 53 ∧ k % 283 = 118 ∧ 103 * k - 81 * m = 682666)) := by
  intros
  simp_all
