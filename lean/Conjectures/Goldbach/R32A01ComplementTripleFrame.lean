import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.Goldbach.R32A01ComplementTripleFrame : (∀ (c d e : ℕ), Nat.Prime c → d - c = 84 → Nat.Prime d → e = c + d → 14 * c + 23 * d = 838613 → (9 * c + 17 * d) % 127 = 86 → c > 22563 → (14 * c + 23 * d = 838613 ∧ Nat.Prime d ∧ c > 22563) ∧ (Nat.Prime c ∧ e = c + d ∧ (9 * c + 17 * d) % 127 = 86 ∧ d - c = 84)) := by
  intros
  simp_all
