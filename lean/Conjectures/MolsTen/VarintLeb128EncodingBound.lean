import Mathlib

theorem Conjectures.MolsTen.VarintLeb128EncodingBound : (∀ (v k : ℕ), v < 128 ^ k → v < 2 ^ (7 * k) ∧ v + 1 ≤ 128 ^ k ∧ 128 ^ k ≤ 128 ^ (k + 1) ∧ 128 ^ (k + 1) = 128 * 128 ^ k) := by
  intro v k hv
  have hk : 128 ^ k = 2 ^ (7 * k) := by
    rw [show (128 : ℕ) = 2 ^ 7 by norm_num, ← pow_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hk]
    exact hv
  · omega
  · have hpos : 0 < 128 ^ k := pow_pos (by norm_num) k
    rw [pow_succ]
    nlinarith
  · rw [pow_succ]
    ring
