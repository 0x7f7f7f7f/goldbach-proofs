import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.Goldbach.Gn28PhasePowerTraceMarigold : (∀ (m n : ℕ), (Nat.Prime m ∧ 143 * m - 121 * n = 808610 ∧ (61 * m + 54 * n) % 277 = 49 ∧ m * 0 = 0 ∧ m % 499 = 122 ∧ n - m = 144 ∧ Nat.Prime n) → (Nat.Prime m ∧ Nat.Prime n ∧ n - m = 144) ∧ (m * 0 = 0 ∧ 143 * m - 121 * n = 808610 ∧ m % 499 = 122 ∧ (61 * m + 54 * n) % 277 = 49)) := by
  intros
  simp_all
