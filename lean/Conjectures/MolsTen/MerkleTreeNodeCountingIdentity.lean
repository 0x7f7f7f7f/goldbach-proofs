import Mathlib

theorem Conjectures.MolsTen.MerkleTreeNodeCountingIdentity : ∀ (k : ℕ), ∑ i ∈ Finset.range (k + 1), 2 ^ i = 2 ^ (k + 1) - 1 ∧ ∑ i ∈ Finset.range (k + 1), 2 ^ i = 2 * 2 ^ k - 1 ∧ ∑ i ∈ Finset.range (k + 1), 2 ^ i < 2 * 2 ^ k ∧ 2 ^ k ≤ ∑ i ∈ Finset.range (k + 1), 2 ^ i := by
  intro k
  have hsum : ∀ t : ℕ, ∑ i ∈ Finset.range t, 2 ^ i = 2 ^ t - 1 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, ih]
      have h : 0 < 2 ^ t := pow_pos (by norm_num) t
      rw [pow_succ]
      omega
  have h := hsum (k + 1)
  have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
  refine ⟨h, by rw [h, pow_succ]; omega, by rw [h, pow_succ]; omega,
    by rw [h, pow_succ]; omega⟩
