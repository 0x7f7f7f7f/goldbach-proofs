import Mathlib

theorem Conjectures.MolsTen.QuotientFilterFingerprintCountingBound : ∀ (q r : ℕ), 2 ^ q * 2 ^ r = 2 ^ (q + r) ∧ 2 ^ q ≤ 2 ^ (q + r) ∧ q + r ≤ 2 ^ (q + r) ∧ 2 ^ (q + r) ≤ 2 ^ (q + r + 1) := by
  intro q r
  have hlt : ∀ u : ℕ, u < 2 ^ u := by
    intro u
    induction u with
    | zero => norm_num
    | succ u ih =>
      rw [pow_succ]
      have h : 0 < 2 ^ u := pow_pos (by norm_num) u
      omega
  refine ⟨by rw [← pow_add],
    pow_le_pow_right₀ (by norm_num) (by omega),
    (hlt (q + r)).le,
    pow_le_pow_right₀ (by norm_num) (by omega)⟩
