import Mathlib

theorem Conjectures.MolsTen.Mm1QueueGeometricBound : ∀ (rho : ℝ) (n : ℕ), 0 ≤ rho → rho < 1 → ∑ i ∈ Finset.range n, rho ^ i = (1 - rho ^ n) / (1 - rho) ∧ ∑ i ∈ Finset.range n, rho ^ i ≤ 1 / (1 - rho) ∧ 1 ≤ ∑ i ∈ Finset.range (n + 1), rho ^ i := by
  intro rho n h0 h1
  have hsum : ∑ i ∈ Finset.range n, rho ^ i =
      (1 - rho ^ n) / (1 - rho) := by
    rw [geom_sum_eq (ne_of_lt h1) n,
      div_eq_div_iff (sub_ne_zero.mpr (ne_of_lt h1))
        (sub_ne_zero.mpr (ne_of_gt h1))]
    ring
  refine ⟨hsum, ?_, ?_⟩
  · rw [hsum, div_le_div_iff_of_pos_right (by linarith : (0 : ℝ) < 1 - rho)]
    nlinarith [pow_nonneg h0 n]
  · have hterm : rho ^ 0 ≤ ∑ i ∈ Finset.range (n + 1), rho ^ i :=
      Finset.single_le_sum (fun i _ => pow_nonneg h0 i)
        (Finset.mem_range.mpr (Nat.succ_pos n))
    simpa using hterm
