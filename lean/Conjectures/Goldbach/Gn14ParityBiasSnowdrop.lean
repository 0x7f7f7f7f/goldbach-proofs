import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.Goldbach.Gn14ParityBiasSnowdrop : (∀ (s t : ℕ), Nat.Prime s → Nat.Prime t → s + 2 = s + 1 + 1 → 93 * s + 119 * t = 8434172 → s < t → t % 601 = 181 → (Nat.Prime s ∧ Nat.Prime t ∧ s < t ∧ s + 2 = s + 1 + 1) ∧ (93 * s + 119 * t = 8434172 ∧ t % 601 = 181)) := by
  intros
  simp_all
