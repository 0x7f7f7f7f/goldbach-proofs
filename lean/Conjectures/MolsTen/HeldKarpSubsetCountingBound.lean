import Mathlib

theorem Conjectures.MolsTen.HeldKarpSubsetCountingBound : ∀ (n : ℕ), ∑ k ∈ Finset.range (n + 1), n.choose k = 2 ^ n ∧ n * (∑ k ∈ Finset.range (n + 1), n.choose k) = n * 2 ^ n ∧ n * 2 ^ n ≤ n ^ 2 * 2 ^ n ∧ 2 ^ n ≤ 3 ^ n := by
  intro n
  have hchoose : ∑ k ∈ Finset.range (n + 1), n.choose k = 2 ^ n :=
    Nat.sum_range_choose n
  refine ⟨hchoose, by rw [hchoose], ?_,
    pow_le_pow_left₀ (by norm_num) (by norm_num) n⟩
  have hnn : n ≤ n ^ 2 := by
    cases n with
    | zero => simp
    | succ m =>
      have h1 : m + 1 ≤ (m + 1) * (m + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
      calc m + 1 ≤ (m + 1) * (m + 1) := h1
        _ = (m + 1) ^ 2 := by ring
  exact Nat.mul_le_mul_right _ hnn
