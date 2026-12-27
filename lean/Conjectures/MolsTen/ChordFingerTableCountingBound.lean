import Mathlib

theorem Conjectures.MolsTen.ChordFingerTableCountingBound : ∀ (m : ℕ), ∑ k ∈ Finset.range m, 2 ^ k = 2 ^ m - 1 ∧ m < 2 ^ m ∧ (∀ k, k < m → 2 ^ k < 2 ^ m) ∧ 2 ^ m ≤ 2 ^ (m + 1) := by
  intro m
  have hsum : ∀ t : ℕ, ∑ k ∈ Finset.range t, 2 ^ k = 2 ^ t - 1 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, ih]
      have h : 0 < 2 ^ t := pow_pos (by norm_num) t
      rw [pow_succ]
      omega
  have hlt : ∀ t : ℕ, t < 2 ^ t := by
    intro t
    induction t with
    | zero => norm_num
    | succ t ih =>
      rw [pow_succ]
      have h : 0 < 2 ^ t := pow_pos (by norm_num) t
      omega
  refine ⟨hsum m, hlt m, fun k hk =>
    pow_lt_pow_right₀ (by norm_num) hk, by
    rw [pow_succ]
    have h : 0 < 2 ^ m := pow_pos (by norm_num) m
    omega⟩
