import Mathlib

theorem Conjectures.MolsTen.KademliaBucketCountingBound : ∀ (B K : ℕ) (c : Fin B → ℕ), (∀ i, c i ≤ K) → ∑ i, c i ≤ B * K ∧ ∑ k ∈ Finset.range B, 2 ^ k = 2 ^ B - 1 ∧ (∀ k : ℕ, 2 ^ k ≤ 2 ^ (k + 1)) := by
  intro B K c hc
  have hgeom : ∀ B : ℕ, ∑ k ∈ Finset.range B, 2 ^ k = 2 ^ B - 1 := by
    intro B
    induction B with
    | zero => simp
    | succ B ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        have hpos : 0 < 2 ^ B := pow_pos (by norm_num) B
        omega
  refine ⟨?_, hgeom B, fun k => by
    rw [pow_succ]
    have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
    omega⟩
  calc ∑ i, c i ≤ ∑ _i : Fin B, K :=
        Finset.sum_le_sum fun i _ => hc i
    _ = B * K := by
        simp [Finset.sum_const, smul_eq_mul]
