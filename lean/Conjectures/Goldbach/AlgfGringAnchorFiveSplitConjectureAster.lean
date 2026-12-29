import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.Goldbach.AlgfGringAnchorFiveSplitConjectureAster : (∀ (a b : ℕ), a / 1 = a → Nat.Prime b → Nat.Prime a → 111 * a - 89 * b = 702250 → b - a = 144 → b % 317 = 313 → (45 * a + 38 * b) % 191 = 189 → (Nat.Prime a ∧ b - a = 144 ∧ Nat.Prime b) ∧ (b % 317 = 313 ∧ a / 1 = a ∧ (45 * a + 38 * b) % 191 = 189 ∧ 111 * a - 89 * b = 702250)) := by
  intros
  simp_all
