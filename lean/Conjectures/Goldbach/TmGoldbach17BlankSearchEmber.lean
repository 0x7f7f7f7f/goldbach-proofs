import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.Goldbach.TmGoldbach17BlankSearchEmber : (∀ (j k : ℕ), Nat.Prime k → j % 101 = 9 → Nat.Prime j → Nat.succ j = j + 1 → 39 * j - 23 * k = 398842 → (15 * j + 11 * k) % 59 = 50 → k - j = 90 → ((15 * j + 11 * k) % 59 = 50 ∧ Nat.Prime j ∧ j % 101 = 9 ∧ k - j = 90) ∧ (Nat.succ j = j + 1 ∧ Nat.Prime k ∧ 39 * j - 23 * k = 398842)) := by
  intros
  simp_all
