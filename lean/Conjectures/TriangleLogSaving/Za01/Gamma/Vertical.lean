import Conjectures.TriangleLogSaving.Za01.Basic

/- Comparison with the real axis via the finite Euler products for Gamma. -/

noncomputable section
namespace ZetaWindow.Gamma

private theorem norm_step (z : ℂ) (hz : 1 < z.re) :
    ‖z‖ ≤ Real.exp (z.im ^ 2 / (2 * (z.re - 1)) - z.im ^ 2 / (2 * z.re)) * z.re := by
  have hx : 0 < z.re := by linarith
  have hy : 0 < z.re - 1 := sub_pos.mpr hz
  let d := z.im ^ 2 / (2 * (z.re - 1)) - z.im ^ 2 / (2 * z.re)
  have hstep : z.im ^ 2 / z.re ^ 2 ≤ d + d := by
    calc
      _ ≤ z.im ^ 2 / ((z.re - 1) * z.re) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hy hx) (by nlinarith)
      _ = d + d := by
        dsimp [d]
        field_simp
        ring
  change ‖z‖ ≤ Real.exp d * z.re
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, pow_two (Real.exp d), ← Real.exp_add]
  calc
    ‖z‖ ^ 2 = (z.im ^ 2 / z.re ^ 2 + 1) * z.re ^ 2 := by
      rw [add_mul, div_mul_cancel₀ _ (pow_ne_zero _ hx.ne'), one_mul]
      linarith only [Complex.sq_norm_sub_sq_re z]
    _ ≤ Real.exp (d + d) * z.re ^ 2 :=
      mul_le_mul_of_nonneg_right
        ((Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr hstep)) (sq_nonneg _)

private theorem product_bound (z : ℂ) (hz : 1 < z.re) (n : ℕ) :
    ‖∏ j ∈ Finset.range n, (z + j)‖ ≤
      Real.exp (z.im ^ 2 / (2 * (z.re - 1))) *
        ‖∏ j ∈ Finset.range n, ((z.re : ℂ) + j)‖ := by
  let d (j : ℕ) := z.im ^ 2 / (2 * (z.re + j - 1))
  have hd (j : ℕ) : 0 ≤ d j := by
    have : 0 < z.re + (j : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    unfold d
    positivity
  rw [Complex.norm_prod, Complex.norm_prod]
  calc
    _ ≤ ∏ j ∈ Finset.range n,
        Real.exp (d j - d (j + 1)) * ‖(z.re : ℂ) + j‖ := by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
      intro j _
      have hj : 1 < z.re + (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
      have hn : ‖(z.re : ℂ) + j‖ = z.re + j := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.norm_of_nonneg (by linarith)]
      have hd' : d (j + 1) = z.im ^ 2 / (2 * (z.re + j)) := by
        simp [d, ← add_assoc]
      rw [hd', hn]
      simpa only [d, Complex.add_re, Complex.add_im, Complex.natCast_re,
        Complex.natCast_im, add_zero] using norm_step (z + j) (by simpa using hj)
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_range_sub']
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
      simpa [d] using sub_le_self (d 0) (hd n)

private theorem sequence_bound (z : ℂ) (hz : 1 < z.re) (n : ℕ) :
    ‖Complex.GammaSeq (z.re : ℂ) n‖ ≤
      Real.exp (z.im ^ 2 / (2 * (z.re - 1))) * ‖Complex.GammaSeq z n‖ := by
  have hp (w : ℂ) (hw : 1 < w.re) : 0 < ‖∏ j ∈ Finset.range (n + 1), (w + j)‖ := by
    refine norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr ?_)
    intro j _
    apply Complex.ne_zero_of_one_lt_re
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hz' : z.re ≠ 0 := by linarith
  rw [Complex.GammaSeq, Complex.GammaSeq, norm_div, norm_div, norm_mul, norm_mul,
    Complex.norm_natCast_cpow_of_re_ne_zero n (by simpa using hz' : (z.re : ℂ).re ≠ 0),
    Complex.norm_natCast_cpow_of_re_ne_zero n hz', Complex.ofReal_re,
    ← mul_div_assoc, div_le_div_iff₀ (hp z.re (by simpa using hz)) (hp z hz)]
  have hx : 0 ≤ (n : ℝ) ^ z.re := Real.rpow_nonneg (by positivity) _
  exact (mul_le_mul_of_nonneg_left (product_bound z hz (n + 1))
    (mul_nonneg hx (norm_nonneg (n.factorial : ℂ)))).trans_eq (by ring)

theorem vertical (z : ℂ) (hz : 1 < z.re) :
    ‖Complex.Gamma (z.re : ℂ)‖ ≤
      Real.exp (z.im ^ 2 / (2 * (z.re - 1))) * ‖Complex.Gamma z‖ := by
  exact le_of_tendsto_of_tendsto (Complex.GammaSeq_tendsto_Gamma z.re).norm
    ((Complex.GammaSeq_tendsto_Gamma z).norm.const_mul _)
    (Filter.Eventually.of_forall (sequence_bound z hz))

theorem vertical_factor (s : ℂ) (hs : 4 ≤ s.re) :
    ‖Complex.Gammaℝ (s.re : ℂ)‖ ≤
      Real.exp (4 * s.im ^ 2 / s.re) * ‖Complex.Gammaℝ s‖ := by
  have hv := vertical (s / 2) (by rw [Complex.div_ofNat_re]; linarith)
  rw [Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_div, Complex.ofReal_ofNat] at hv
  have he : (s.im / 2) ^ 2 / (2 * (s.re / 2 - 1)) ≤ 4 * s.im ^ 2 / s.re := by
    rw [div_le_div_iff₀ (by linarith : 0 < 2 * (s.re / 2 - 1)) (by linarith : 0 < s.re)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg s.im)]
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, norm_mul, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
    Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
    Complex.div_ofNat_re, Complex.div_ofNat_re, Complex.neg_re, Complex.neg_re,
    Complex.ofReal_re, mul_left_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left
    (hv.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (norm_nonneg _)))
    (Real.rpow_nonneg Real.pi_pos.le _)

end ZetaWindow.Gamma
