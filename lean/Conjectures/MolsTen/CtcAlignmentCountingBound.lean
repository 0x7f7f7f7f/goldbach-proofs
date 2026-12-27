import Mathlib

theorem Conjectures.MolsTen.CtcAlignmentCountingBound : ∀ (k t : ℕ), 0 < k → k ^ t ≤ (k + 1) ^ t ∧ (k + 1) ^ (t + 1) = (k + 1) * (k + 1) ^ t ∧ t ≤ (k + 1) ^ t ∧ 1 ≤ (k + 1) ^ t := by
  intro k t hk
  have hlt : ∀ u : ℕ, u < 2 ^ u := by
    intro u
    induction u with
    | zero => norm_num
    | succ u ih =>
      rw [pow_succ]
      have h : 0 < 2 ^ u := pow_pos (by norm_num) u
      omega
  refine ⟨pow_le_pow_left₀ (by omega) (by omega) t, by
    rw [pow_succ'], le_trans (hlt t).le
    (pow_le_pow_left₀ (by norm_num) (by omega) t),
    Nat.one_le_pow t _ (by omega)⟩
