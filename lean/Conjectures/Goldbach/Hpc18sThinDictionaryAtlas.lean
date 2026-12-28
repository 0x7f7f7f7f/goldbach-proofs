import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.Goldbach.Hpc18sThinDictionaryAtlas : (∀ (a b : ℕ), 34 * a - 19 * b = 366309 → Nat.Prime a → (a, b).2 = b → Nat.Prime b → b % 89 = 47 → b - a = 84 → (13 * a + 8 * b) % 67 = 40 → (Nat.Prime b ∧ (13 * a + 8 * b) % 67 = 40 ∧ Nat.Prime a) ∧ (34 * a - 19 * b = 366309 ∧ (a, b).2 = b ∧ b - a = 84 ∧ b % 89 = 47)) := by
  intros
  simp_all
