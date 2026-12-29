import Mathlib

theorem Conjectures.Liuxiv.P1IntertwinerSeries : (∀ (q : ℝ), 1 < q →
  let M : ℂ → ℂ := fun z : ℂ => ((q : ℂ) - z ^ 2) / (1 - (q : ℂ) * z ^ 2)
  ∀ z : ℂ,
    (q * ‖z‖ ^ 2 < 1 →
      HasSum (fun n : ℕ => ((q : ℂ) ^ 2 - 1) * (q : ℂ) ^ n * z ^ (2 * n + 2))
        (M z - (q : ℂ))) ∧
    (z ≠ 0 → z ^ 2 ≠ (q : ℂ) → (q : ℂ) * z ^ 2 ≠ 1 →
      M z * M z⁻¹ = 1) ∧
    (‖z‖ = 1 → ‖M z‖ = 1)) := by
  intro q hq M z
  have hq0 : 0 < q := by linarith
  have nq : ‖(q : ℂ)‖ = q := by simp [Real.norm_of_nonneg hq0.le]
  refine ⟨fun hz => ?_, fun hz h1 h2 => ?_, fun hz => ?_⟩
  · have hr : ‖(q : ℂ) * z^2‖ < 1 := by rwa [norm_mul, norm_pow, nq]
    have hn : 1 - (q : ℂ) * z^2 ≠ 0 := sub_ne_zero.mpr (by
      intro h
      rw [← h, norm_one] at hr
      exact lt_irrefl _ hr)
    convert (hasSum_geometric_of_norm_lt_one hr).mul_left (((q : ℂ)^2 - 1) * z^2) using 1
    · ext n
      rw [mul_pow, pow_add, pow_mul]
      ring
    · dsimp [M]
      field_simp
      ring
  · have hd : 1 - (q : ℂ) * z^2 ≠ 0 := sub_ne_zero.mpr (Ne.symm h2)
    have he : z^2 - (q : ℂ) ≠ 0 := sub_ne_zero.mpr h1
    dsimp [M]
    rw [inv_pow]
    field_simp
    ring
  · have h1 : z^2 ≠ (q : ℂ) := by
      intro h
      rw [← h, norm_pow, hz, one_pow] at nq
      exact hq.ne nq
    have hc : z * starRingEnd ℂ z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
    have hd : 1 - (q : ℂ) * z^2 = starRingEnd ℂ ((q : ℂ) - z^2) * (-z^2) := by
      rw [map_sub, map_pow, Complex.conj_ofReal]
      linear_combination -(z * starRingEnd ℂ z + 1) * hc
    dsimp [M]
    rw [norm_div, hd, norm_mul, norm_neg, norm_pow, hz, one_pow, mul_one, Complex.norm_conj]
    exact div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h1.symm))
