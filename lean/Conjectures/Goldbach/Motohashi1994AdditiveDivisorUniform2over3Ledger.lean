import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.Goldbach.Motohashi1994AdditiveDivisorUniform2over3Ledger : (∀ (r s : ℕ), r > 21800 → (13 * r + 11 * s) % 83 = 82 → Nat.Prime r → 9 * r + 20 * s = 634573 → Nat.Prime s → s - r = 94 → (9 * r + 20 * s = 634573 ∧ Nat.Prime s ∧ r > 21800) ∧ (Nat.Prime r ∧ s - r = 94 ∧ (13 * r + 11 * s) % 83 = 82)) := by
  intros
  simp_all
