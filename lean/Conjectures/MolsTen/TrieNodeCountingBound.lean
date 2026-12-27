import Mathlib

theorem Conjectures.MolsTen.TrieNodeCountingBound : ∀ (w L sigma depth nodes : ℕ) (len : Fin w → ℕ), (∀ i, len i ≤ L) → nodes ≤ (∑ i, len i) + 1 → 0 < sigma → ∑ i, len i ≤ w * L ∧ nodes ≤ w * L + 1 ∧ 1 ≤ sigma ^ depth ∧ sigma ^ depth ≤ sigma ^ (depth + 1) := by
  intro w L sigma depth nodes len hlen hnodes hsigma
  have hsum : ∑ i, len i ≤ w * L := by
    calc ∑ i, len i ≤ ∑ _i : Fin w, L :=
          Finset.sum_le_sum (fun i _ => hlen i)
      _ = w * L := by simp
  refine ⟨hsum, by omega, Nat.one_le_pow depth sigma hsigma, ?_⟩
  calc sigma ^ depth ≤ sigma ^ depth * sigma :=
        Nat.le_mul_of_pos_right _ hsigma
    _ = sigma ^ (depth + 1) := (pow_succ sigma depth).symm
