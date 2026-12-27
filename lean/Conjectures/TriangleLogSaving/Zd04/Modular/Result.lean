import Conjectures.TriangleLogSaving.Zd04.Modular.Height

noncomputable section
open ZetaWindow
open scoped Real
namespace HalfLog
namespace Modular

private lemma height {v : ℂ} (hv : 0 < v.im) (ha : |v.re| ≤ v.im) :
    1 / (2 * v.im) ≤ (-1 / v).im := by
  rw [neg_div, one_div v, Complex.neg_im, Complex.inv_im, ← neg_div, neg_neg,
    div_le_div_iff₀ (by positivity) (Complex.normSq_pos.mpr (nz hv)), Complex.normSq_apply]
  have h := sq_le_sq.mpr (ha.trans (le_abs_self _))
  nlinarith

private lemma height_half {v : ℂ} (hv : 0 < v.im) (hy : v.im ≤ 1) (ha : |v.re| ≤ v.im) :
    1 / 2 ≤ (-1 / v).im :=
  (div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < 2 * v.im)
    (by linarith : 2 * v.im ≤ 2)).trans (height hv ha)

private lemma factor_lower {v : ℂ} (hv : 0 < v.im) (hy : v.im ≤ 1) : v.im ≤ ‖factor v‖ := by
  apply (sq_le_sq₀ hv.le (norm_nonneg _)).mp
  rw [← norm_pow, factor_sq, norm_mul, norm_neg, Complex.norm_I, one_mul]
  exact (pow_le_of_le_one hv.le hy two_ne_zero).trans (Complex.im_le_norm _)

private lemma exponential_decay (n : ℕ) {y t : ℝ} (hy : 0 < y) (ht : 1 / (2 * y) ≤ t) :
    Real.exp (-π * t / 4) ≤ (8 ^ n * (n.factorial : ℝ)) * y ^ n := by
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht
  have h : 1 / (8 * y) ≤ π * t / 4 := by
    rw [show 1 / (8 * y) = 1 / (2 * y) / 4 by rw [div_div]; ring_nf]
    nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) ht'.le]
  calc
    _ ≤ Real.exp (-(1 / (8 * y))) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (1 / (8 * y)))⁻¹ := Real.exp_neg _
    _ ≤ ((1 / (8 * y)) ^ n / (n.factorial : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) (Real.pow_div_factorial_le_exp (1 / (8 * y)) (by positivity) n)
    _ = _ := by rw [inv_div, one_div, inv_pow, div_inv_eq_mul, mul_pow]; ring

private lemma theta_decay (m : ℕ) : ∃ A : ℝ, 0 < A ∧ ∀ v : ℂ, 0 < v.im → v.im ≤ 1 →
    |v.re| ≤ v.im → ‖jacobiTheta (1 + v)‖ ≤ A * v.im ^ m := by
  obtain ⟨B, hB, hb⟩ := theta_upper
  refine ⟨B * (8 ^ (m + 1) * ((m + 1).factorial : ℝ)), by positivity, fun v hv hy ha => ?_⟩
  apply le_of_mul_le_mul_left _ hv
  calc
    _ ≤ ‖factor v‖ * ‖jacobiTheta (1 + v)‖ :=
      mul_le_mul_of_nonneg_right (factor_lower hv hy) (norm_nonneg _)
    _ = ‖jacobiTheta ((-1 / v) / 4) - jacobiTheta (-1 / v)‖ := by
      rw [← norm_mul, theta_inverted hv]
    _ ≤ B * Real.exp (-π * (-1 / v).im / 4) := hb _ (height_half hv hy ha)
    _ ≤ B * ((8 ^ (m + 1) * ((m + 1).factorial : ℝ)) * v.im ^ (m + 1)) :=
      mul_le_mul_of_nonneg_left (exponential_decay (m + 1) hv (height hv ha)) hB.le
    _ = _ := by rw [pow_succ v.im]; ring

private lemma ratio_bound : ∃ D : ℝ, 0 < D ∧ ∀ v : ℂ, 0 < v.im → v.im ≤ 1 →
    |v.re| ≤ v.im → ‖jacobiTheta (1 + v) / ModularForm.eta (1 + v)‖ ≤ D := by
  obtain ⟨B, hB, hb⟩ := theta_upper
  obtain ⟨c, hc, he⟩ := eta_lower
  refine ⟨B / c, by positivity, fun v hv hy ha => ?_⟩
  have hw := height_half hv hy ha
  rw [norm_div, norm_eta_one_add, div_le_iff₀ (norm_pos_iff.mpr (ModularForm.eta_ne_zero hv))]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (factor_ne hv))
  rw [← norm_mul, theta_inverted hv, mul_left_comm _ (B / c), ← norm_mul, ← eta_S hv]
  refine (hb _ hw).trans ?_
  rw [show B * Real.exp (-π * (-1 / v).im / 4) =
      B / c * (c * Real.exp (-π * (-1 / v).im / 4)) by rw [← mul_assoc, div_mul_cancel₀ _ hc.ne']]
  exact mul_le_mul_of_nonneg_left (he _ hw) (by positivity)

lemma cone_bound (k m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ v : ℂ, 0 < v.im → v.im ≤ 1 →
    |v.re| ≤ v.im → ‖form k (1 + v)‖ ≤ C * v.im ^ m := by
  obtain ⟨A, hA, ht⟩ := theta_decay m
  obtain ⟨D, hD, hr⟩ := ratio_bound
  refine ⟨A ^ 3 * (D ^ 12) ^ k, by positivity, fun v hv hy ha => ?_⟩
  have hpow : (v.im ^ m) ^ 3 ≤ v.im ^ m :=
    pow_le_of_le_one (by positivity) (pow_le_one₀ hv.le hy) (by norm_num)
  have ht' := pow_le_pow_left₀ (norm_nonneg _) (ht v hv hy ha) 3
  rw [mul_pow] at ht'
  have hr' := pow_le_pow_left₀ (norm_nonneg _) (hr v hv hy ha) 12
  unfold form
  rw [norm_mul, norm_pow, norm_pow, norm_pow]
  refine (mul_le_mul (ht'.trans (mul_le_mul_of_nonneg_left hpow (by positivity)))
    (pow_le_pow_left₀ (by positivity) hr' k) (by positivity) (by positivity)).trans_eq ?_
  ring

end Modular

theorem form_diff (k : ℕ) (z : ℂ) (hz : 0 < z.im) : DifferentiableAt ℂ (form k) z := by
  have ht := differentiableAt_jacobiTheta hz
  have he := ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet (z := z) hz
  exact (ht.pow 3).mul (((ht.div he (ModularForm.eta_ne_zero hz)).pow 12).pow k)

theorem form_period (k : ℕ) (z : ℂ) (hz : 0 < z.im) : form k (2 + z) = form k z := by
  have he := ModularForm.eta_ne_zero (z := z) hz
  have hr : (jacobiTheta (2 + z) / ModularForm.eta (2 + z)) ^ 12 =
      (jacobiTheta z / ModularForm.eta z) ^ 12 := by
    rw [jacobiTheta_two_add, div_pow, Modular.eta_two_add_pow, div_eq_iff (pow_ne_zero 12 he),
      ← mul_pow, div_mul_cancel₀ _ he]
  unfold form
  rw [hr, jacobiTheta_two_add]

theorem form_S (k : ℕ) (z : ℂ) (hz : 0 < z.im) :
    form k (-1 / z) = ((-Complex.I * z) ^ (1 / 2 : ℂ)) ^ 3 * form k z := by
  unfold form
  rw [Modular.theta_S hz, Modular.eta_S hz, mul_div_mul_left _ _ (Modular.factor_ne hz),
    mul_pow, mul_assoc]
  simp only [Modular.factor, Complex.sqrt, one_div]

theorem form_cusp (k : ℕ) : cusp (form k) := by
  intro m
  obtain ⟨C, hC, h⟩ := Modular.cone_bound k m
  refine ⟨C, hC, fun z hz hy ha => ?_⟩
  rcases ha with hp | hn
  · have hv : (z - 1).im = z.im := by simp
    have hr : |(z - 1).re| ≤ (z - 1).im := by simpa using hp
    have hb := h (z - 1) (by rwa [hv]) (by rwa [hv]) hr
    rwa [show 1 + (z - 1) = z by ring, hv] at hb
  · have hv : (z + 1).im = z.im := by simp
    have hr : |(z + 1).re| ≤ (z + 1).im := by simpa using hn
    have hb := h (z + 1) (by rwa [hv]) (by rwa [hv]) hr
    rwa [show 1 + (z + 1) = 2 + z by ring, form_period k z hz, hv] at hb

end HalfLog
