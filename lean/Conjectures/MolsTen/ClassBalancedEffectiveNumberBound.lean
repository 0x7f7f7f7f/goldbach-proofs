import Mathlib

theorem Conjectures.MolsTen.ClassBalancedEffectiveNumberBound : ∀ (beta : ℝ) (n : ℕ), 0 ≤ beta → beta < 1 → 0 < n → (1 - beta ^ n) / (1 - beta) = ∑ i ∈ Finset.range n, beta ^ i ∧ 1 ≤ ∑ i ∈ Finset.range n, beta ^ i ∧ ∑ i ∈ Finset.range n, beta ^ i ≤ n ∧ beta ^ n < 1 := by
  intro beta n hb0 hb1 hn
  have hgeom : (∑ i ∈ Finset.range n, beta ^ i) * (beta - 1) =
      beta ^ n - 1 := geom_sum_mul beta n
  have hone : (1 : ℝ) ≤ ∑ i ∈ Finset.range n, beta ^ i := by
    have h := Finset.single_le_sum
      (f := fun i => beta ^ i)
      (fun i _ => pow_nonneg hb0 i)
      (Finset.mem_range.mpr hn)
    simpa using h
  have hle : ∑ i ∈ Finset.range n, beta ^ i ≤ n := by
    have h := Finset.sum_le_card_nsmul (Finset.range n)
      (fun i => beta ^ i) 1
      (fun i _ => pow_le_one₀ hb0 hb1.le)
    rwa [Finset.card_range, nsmul_eq_mul, mul_one] at h
  refine ⟨by
    have hne : (1 : ℝ) - beta ≠ 0 := by linarith
    field_simp
    nlinarith [hgeom], hone, hle,
    pow_lt_one₀ hb0 hb1 (by omega)⟩
