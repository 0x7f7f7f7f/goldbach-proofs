import Mathlib

theorem Conjectures.MolsTen.ViterbiTrellisPathCountingBound : ∀ (s t : ℕ), 0 < s → s ^ (t + 1) = s * s ^ t ∧ t * (s * s) ≤ (t + 1) * (s * s) ∧ s ≤ s ^ (t + 1) ∧ s ^ t ≤ s ^ (t + 1) ∧ t * (s * s) + s = s * (t * s + 1) := by
  intro s t hs
  refine ⟨by rw [pow_succ'], Nat.mul_le_mul_right _ (by omega),
    by
      have h : s ^ 1 ≤ s ^ (t + 1) := pow_le_pow_right₀ hs (show 1 ≤ t + 1 by omega)
      simpa using h, by
      have h : s ^ t ≤ s ^ (t + 1) := pow_le_pow_right₀ hs (show t ≤ t + 1 by omega)
      exact h, by ring⟩
