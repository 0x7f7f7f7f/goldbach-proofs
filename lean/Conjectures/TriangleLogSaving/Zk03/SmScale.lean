import Conjectures.TriangleLogSaving.Zk03.Scale
import Conjectures.TriangleLogSaving.Zk03.IntFour

/- The mode differentiation and moment rescaling adapt allezgavin's ZK01.Mode
   and ZK01.Scale. The boundary terms control the fourth moment after smoothing. -/
noncomputable section
open MeasureTheory ZE
open scoped Real
namespace QuartZ

private lemma wave_decay (x : ℝ) : x^4 * K x ≤ (2*(π/2)^2 + π)^2 := by
  let p := π/2
  let c := Complex.I * x
  let e := fun t : ℝ => Complex.exp (c * t)
  let g := fun t : ℝ => c * (Real.cos (π*t/2) : ℂ) + (p : ℂ) * (Real.sin (π*t/2) : ℂ)
  let f := fun t : ℝ => (Real.cos (π*t/2) : ℂ) * e t
  have hd (t : ℝ) : HasDerivAt (fun y => g y * e y)
      (((p:ℂ)^2 - (x:ℂ)^2) * f t) t := by
    have ht : HasDerivAt (fun y => π*y/2) p t := by
      simpa [p] using (((hasDerivAt_id' t).const_mul π).div_const 2)
    have he : HasDerivAt (fun y : ℝ => c * y) c t := by
      simpa using ((hasDerivAt_id' t).ofReal_comp.const_mul c)
    have hc : c^2 = -(x:ℂ)^2 := by unfold c; rw [mul_pow, Complex.I_sq, neg_one_mul]
    convert (((ht.cos.ofReal_comp.const_mul c).add
      (ht.sin.ofReal_comp.const_mul (p : ℂ))).mul he.cexp) using 1
    simp only [f, e, Pi.add_apply, Complex.ofReal_neg, Complex.ofReal_mul]
    linear_combination -((Real.cos (π*t/2) : ℂ) * Complex.exp (c * t)) * hc
  have hi : IntervalIntegrable (fun t => ((p:ℂ)^2 - (x:ℂ)^2) * f t) volume (-1) 1 :=
    Continuous.intervalIntegrable (by unfold f e; fun_prop) _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := -1) (b := 1) (fun t _ => hd t) hi
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1), integral_const_mul] at h
  change ((p:ℂ)^2 - (x:ℂ)^2) * wave x = g 1 * e 1 - g (-1) * e (-1) at h
  have h' : (x:ℂ)^2 * wave x = (p:ℂ)^2 * wave x - (g 1 * e 1 - g (-1) * e (-1)) := by
    rw [← h]; ring
  have he (t : ℝ) : ‖e t‖ = 1 := by simp [e, c, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hp : 0 < p := by unfold p; positivity
  have hg : g 1 = p := by simp [g]
  have hg' : g (-1) = -(p:ℂ) := by
    simp [g, neg_div]
  have hw : ‖wave x‖ ≤ 2 := by
    have hmax := mode.2.2.2.1 x
    unfold K at hmax
    nlinarith
  have hx : x^2 * ‖wave x‖ ≤ 2*p^2 + π := by
    calc
      _ = ‖(x:ℂ)^2 * wave x‖ := by rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ ≤ ‖(p:ℂ)^2 * wave x‖ + (‖g 1 * e 1‖ + ‖g (-1) * e (-1)‖) := by
        rw [h']
        exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
      _ ≤ _ := by
        simp only [hg, hg', norm_mul, norm_neg, he, mul_one, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hp]
        linarith [mul_le_mul_of_nonneg_left hw (sq_nonneg p), show 2*p = π by unfold p; ring]
  rw [K, show x^4 = (x^2)^2 by ring, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hx 2

private lemma sinc_upper (x : ℝ) : Real.sinc x ^ 2 ≤ 1 := by
  simpa using sq_le_sq.mpr (show |Real.sinc x| ≤ |(1:ℝ)| by simpa using Real.abs_sinc_le_one x)

private lemma sinc_loss (x : ℝ) : 1 - Real.sinc x ^ 2 ≤ 4*x^2 := by
  by_cases h : |x| < π/2
  · have hg := Real.one_sub_sq_div_two_le_cos.trans (Real.cos_le_sinc h)
    nlinarith [sq_nonneg (1-Real.sinc x)]
  · have hg : 1 ≤ |x| := by linarith [Real.pi_gt_three, le_of_not_gt h]
    nlinarith [sq_abs x, sq_nonneg (Real.sinc x)]

private lemma sinc_int : Integrable (fun x : ℝ => Real.sinc x ^ 2) := by
  refine (integrable_inv_one_add_sq.const_mul 2).mono'
    (Real.continuous_sinc.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hx : Real.sinc x * x = Real.sin x := by
    by_cases h : x = 0
    · simp [h]
    · rw [Real.sinc_of_ne_zero h, div_mul_cancel₀ _ h]
  rw [mul_add, mul_one, ← mul_pow, hx]
  linarith [sinc_upper x, Real.sin_sq_add_cos_sq x, sq_nonneg (Real.cos x)]

private lemma gaussian_le (x : ℝ) : Real.exp (-(x^2)) ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))

private lemma quartic_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : fast 2 (smooth a b)) :
    m4 (smooth a b) ≤ ((2*(π/2)^2 + π)^2 * (∫ x : ℝ, Real.sinc x ^ 2)) / (a^4*b) := by
  let D := (2*(π/2)^2 + π)^2
  have h (x : ℝ) : x^4 * raw a x ≤ D/a^4 := by
    rw [le_div_iff₀ (by positivity), raw]
    calc
      _ = Real.exp (-(x^2)) * ((a*x)^4 * K (a*x)) := by ring
      _ ≤ 1 * D := mul_le_mul (gaussian_le x) (wave_decay (a*x))
        (mul_nonneg (by positivity) (mode.2.1 _)) zero_le_one
      _ = D := one_mul _
  calc
    _ ≤ ∫ x : ℝ, D/a^4 * Real.sinc (b*x)^2 := by
      refine integral_mono (fourInt hf) ((sinc_int.comp_mul_left' hb.ne').const_mul _) ?_
      intro x
      change x^4 * smooth a b x ≤ D/a^4 * Real.sinc (b*x)^2
      rw [smooth, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h x) (sq_nonneg _)
    _ = _ := by
      rw [integral_const_mul, Measure.integral_comp_mul_left (fun x => Real.sinc x ^ 2),
        abs_of_pos (by positivity), smul_eq_mul]
      unfold D
      ring

private lemma loss_bound {a b : ℝ} (ha : 0 < a)
    (hr : fast 2 (raw a)) (hf : fast 2 (smooth a b)) :
    (∫ x, raw a x) - (∫ x, smooth a b x) ≤ (π^2*b^2/a^2)*((∫ x, K x)/a) := by
  obtain ⟨_,hn,_,_,_,hj,_,he⟩ := mode
  have hj' : Integrable (fun x => x^2 * K (a*x)) := by
    convert (hj.comp_mul_left' ha.ne').const_mul (a^2)⁻¹ using 1
    ext x
    field_simp
  have hm : (∫ x : ℝ, x^2*K (a*x)) = (π^2/(4*a^2))*((∫ x, K x)/a) := by
    calc
      _ = (a^2)⁻¹ * (∫ x : ℝ, (a*x)^2 * K (a*x)) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        field_simp
      _ = _ := by
        rw [Measure.integral_comp_mul_left (fun x => x^2 * K x), abs_of_pos (by positivity),
          smul_eq_mul, he]
        ring
  rw [← integral_sub (nInt hr) (nInt hf)]
  calc
    _ ≤ ∫ x : ℝ, 4*b^2 * (x^2*K (a*x)) := by
      refine integral_mono ((nInt hr).sub (nInt hf)) (hj'.const_mul _) ?_
      intro x
      change raw a x - smooth a b x ≤ 4*b^2 * (x^2*K (a*x))
      rw [smooth, ← mul_one_sub]
      have hraw : raw a x ≤ K (a*x) :=
        mul_le_of_le_one_left (hn _) (gaussian_le x)
      refine (mul_le_mul hraw (sinc_loss (b*x)) (sub_nonneg.mpr (sinc_upper _)) (hn _)).trans ?_
      exact le_of_eq (by ring)
    _ = _ := by rw [integral_const_mul, hm]; ring

private lemma cost_bound {a b : ℝ} (hr : fast 2 (raw a)) (hf : fast 2 (smooth a b))
    (hn : ∀ x, 0 ≤ raw a x) :
    cost (smooth a b) - (∫ x, smooth a b x) ≤ cost (raw a) - (∫ x, raw a x) := by
  unfold cost
  rw [← integral_sub (nCostInt hf) (nInt hf), ← integral_sub (nCostInt hr) (nInt hr)]
  refine integral_mono ((nCostInt hf).sub (nInt hf)) ((nCostInt hr).sub (nInt hr)) ?_
  intro x
  change Real.cosh (x/2)*smooth a b x - smooth a b x ≤ Real.cosh (x/2)*raw a x - raw a x
  rw [← sub_one_mul, ← sub_one_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hn _) (sinc_upper _))
    (sub_nonneg.mpr (Real.one_le_cosh _))

theorem smscale : ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ a b : ℝ, 0 < a → 0 < b →
    fast 4 (smooth a b) ∧ sym (smooth a b) ∧ (∀ x, 0 ≤ smooth a b x) ∧
    (1 - π^2/(4*a^2) - π^2*b^2/a^2)*((∫ x, K x)/a) ≤ (∫ x, smooth a b x) ∧
    cost (smooth a b) - (∫ x, smooth a b x) ≤ (π^2/(32*a^2))*((∫ x, K x)/a) ∧
    m4 (smooth a b) ≤ K₀ / (a^4*b) := by
  let D := (2*(π/2)^2 + π)^2 * (∫ x : ℝ, Real.sinc x ^ 2)
  have hD : 0 ≤ D := mul_nonneg (sq_nonneg _) (integral_nonneg (fun _ => sq_nonneg _))
  refine ⟨D+1, by positivity, ?_⟩
  intro a b ha hb
  obtain ⟨hr,hs,hn,hm,hc⟩ := scale a ha
  have hnn (x : ℝ) : 0 ≤ smooth a b x := mul_nonneg (hn _) (sq_nonneg _)
  have hf : fast 4 (smooth a b) := by
    obtain ⟨C,hC,h⟩ := hr.2
    refine ⟨hr.1.mul ((Real.continuous_sinc.comp (continuous_const.mul continuous_id')).pow 2),
      C,hC,fun x => ?_⟩
    rw [abs_of_nonneg (hnn _)]
    exact (mul_le_of_le_one_right (hn x) (sinc_upper _)).trans ((le_abs_self _).trans (h x))
  have hr' := nSlow (by norm_num : (2:ℝ) ≤ 4) hr
  have hf' := nSlow (by norm_num : (2:ℝ) ≤ 4) hf
  refine ⟨hf, ?_, hnn, ?_, (cost_bound hr' hf' hn).trans hc, ?_⟩
  · intro x
    rw [smooth, smooth, hs, mul_neg, Real.sinc_neg]
  · rw [sub_mul]
    linarith only [hm, loss_bound ha hr' hf']
  · exact (quartic_bound ha hb hf').trans
      (div_le_div_of_nonneg_right (show D ≤ D+1 by linarith) (by positivity))

end QuartZ
