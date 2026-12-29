import Conjectures.TriangleLogSaving.Zk04.Defs

/- Adapted from allezgavin's ZE01 Inverse. Here the contour may shift arbitrarily
   far to the left, with a separate integrable majorant on each rectangle. -/
noncomputable section
open ZE MeasureTheory Filter Set FourierTransform
open scoped Topology ComplexConjugate Interval Real

namespace Causal

private def kernel (H : ℂ → ℂ) (x : ℝ) (z : ℂ) :=
  Complex.exp (-z * x) * H z

private def sectionH (H : ℂ → ℂ) (a t : ℝ) :=
  H (a + ((2 * π * t : ℝ) : ℂ) * Complex.I)

variable {H : ℂ → ℂ} {T a : ℝ} {n : ℕ}

private lemma upper (ha : a ≤ 3) {b : ℝ} (h : b ∈ [[(0 : ℝ), a]]) : b ≤ 3 :=
  h.2.trans (max_le (by norm_num) ha)

private def major (T : ℝ) (n : ℕ) := (1/T^7)*(T/(T-3))^n

private lemma kernelBound (hT : 10 ≤ T) (hb : Bound T n H)
    (x t : ℝ) (ha : a ≤ 3) {b : ℝ} (h : b ∈ [[(0 : ℝ), a]]) :
    ‖kernel H x (b + t * Complex.I)‖ ≤ Real.exp (|a| * |x|) *
      (major T n / (1+((T+|a|)⁻¹*t)^2)) := by
  have hb3 := upper ha h
  have ht : 0 < T := by linarith
  have hba : |b| ≤ |a| := by simpa using abs_sub_left_of_mem_uIcc h
  have hh := hb (b + t * Complex.I) (by simpa using hb3)
  simp at hh
  rw [kernel, norm_mul, Complex.norm_exp]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hh.trans ?_) (norm_nonneg _) (Real.exp_pos _).le
  · simp
    calc
      _ ≤ |b * x| := neg_le_abs _
      _ ≤ _ := by rw [abs_mul]; gcongr
  · have hu : 0 < T - 3 := by linarith
    have hu' : 0 < T - b := by linarith
    have hle : T - b ≤ T + |a| := by linarith [neg_le_abs b]
    unfold major
    rw [one_div, inv_mul_eq_div (T+|a|) t, div_pow t, div_pow t]
    gcongr

private lemma verticalInt (hT : 10 ≤ T) (hs : analyticLeft H) (hb : Bound T n H)
    (x : ℝ) (ha : a ≤ 3) :
    Integrable (fun t : ℝ => kernel H x (a + t * Complex.I)) := by
  have hc : Continuous (fun t : ℝ => kernel H x (a + t * Complex.I)) := by
    rw [continuous_iff_continuousAt]
    intro t
    refine ContinuousAt.mul (by fun_prop : ContinuousAt
      (fun t : ℝ => Complex.exp (-(a + t * Complex.I) * x)) t) ?_
    exact (hs (a + t * Complex.I) (by simpa using (show a < 4 by linarith))).continuousAt.comp
      (f := fun t : ℝ => a + t * Complex.I) (by fun_prop)
  have ht : 0 < T := by linarith
  refine (((integrable_inv_one_add_mul_sq (by positivity : (T+|a|)⁻¹ ≠ 0)).const_mul
    (major T n)).const_mul (Real.exp (|a| * |x|))).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
  simpa only [div_eq_mul_inv] using kernelBound hT hb x t ha right_mem_uIcc

private lemma horizontalZero (hT : 10 ≤ T) (hb : Bound T n H)
    (x : ℝ) (ha : a ≤ 3) {f : ℝ → ℝ} (hf : ∀ t, (f t)^2 = t^2) :
    Tendsto (fun t => ∫ u : ℝ in (0:ℝ)..a, kernel H x (u + f t * Complex.I))
      atTop (𝓝 0) := by
  have ht : 0 < T := by linarith
  have hup : Tendsto (fun t : ℝ => (T+|a|)⁻¹*t) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have hlim : Tendsto (fun t : ℝ => major T n / (1+((T+|a|)⁻¹*t)^2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun t => le_add_of_nonneg_left
      (by norm_num : (0:ℝ) ≤ 1)) ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hup))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _)
    (g := fun t => Real.exp (|a| * |x|) * (major T n / (1+((T+|a|)⁻¹*t)^2)) * |a - 0|) ?_ ?_
  · intro t
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    simpa only [mul_pow, hf] using kernelBound hT hb x (f t) ha (uIoc_subset_uIcc hu)
  · simpa using (hlim.const_mul (Real.exp (|a| * |x|))).mul_const |a - 0|

private lemma contour (hT : 10 ≤ T) (hs : analyticLeft H)
    (hb : Bound T n H)
    (x : ℝ) (ha : a ≤ 3) :
    (∫ t : ℝ, kernel H x (a + t * Complex.I)) =
      ∫ t : ℝ, kernel H x ((0 : ℝ) + t * Complex.I) := by
  have hneg := horizontalZero hT hb x ha (f := fun t => -t) (fun _ => neg_sq _)
  have hpos := horizontalZero hT hb x ha (f := id) (fun _ => rfl)
  have hv (b : ℝ) (hb' : b ≤ 3) :=
    intervalIntegral_tendsto_integral (verticalInt hT hs hb x hb') tendsto_neg_atTop_atBot tendsto_id
  have ht := (((hneg.sub hpos).add ((hv a ha).const_mul Complex.I)).sub
    ((hv 0 (by norm_num)).const_mul Complex.I))
  have hzero := tendsto_nhds_unique ht (b := (0 : ℂ)) (by
    refine tendsto_const_nhds.congr (fun t => ?_)
    symm
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (kernel H x)
      (-(t : ℂ) * Complex.I) (a + t * Complex.I) (by
        intro z hz
        have hza : z.re ∈ [[(0 : ℝ), a]] := by simpa using hz.1
        have hz' := upper ha hza
        apply DifferentiableAt.differentiableWithinAt
        exact DifferentiableAt.mul (by fun_prop : DifferentiableAt ℂ
          (fun z : ℂ => Complex.exp (-z * x)) z) (hs z (by linarith)).differentiableAt)
    simpa [smul_eq_mul] using hrect)
  simp only [sub_self, zero_add, sub_eq_zero] at hzero
  exact mul_left_cancel₀ Complex.I_ne_zero hzero

private lemma scaled (H : ℂ → ℂ) (x a : ℝ) :
    Complex.exp (-(a : ℂ) * x) * 𝓕 (sectionH H a) x =
      |(2 * π)⁻¹| • ∫ t : ℝ, kernel H x (a + t * Complex.I) := by
  rw [← Measure.integral_comp_mul_left (fun t : ℝ => kernel H x (a + t * Complex.I)),
    Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [smul_eq_mul, ← mul_assoc, ← Complex.exp_add, kernel, sectionH]
  congr 2
  push_cast
  ring

private lemma shift (hT : 10 ≤ T) (hs : analyticLeft H)
    (hb : Bound T n H)
    (x : ℝ) (ha : a ≤ 3) :
    Complex.exp (-(a : ℂ) * x) * 𝓕 (sectionH H a) x = 𝓕 (sectionH H 0) x := by
  rw [scaled, contour hT hs hb x ha, ← scaled H x 0]
  simp

private lemma sectionCont (hs : analyticLeft H) (ha : a ≤ 3) :
    Continuous (sectionH H a) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact (hs (a + ((2 * π * t : ℝ) : ℂ) * Complex.I)
    (by simpa using (show a < 4 by linarith))).continuousAt.comp
    (f := fun t : ℝ => a + ((2 * π * t : ℝ) : ℂ) * Complex.I) (by fun_prop)

private def amp (T : ℝ) (n : ℕ) (a : ℝ) := (1/T^7)*(T/(T-a))^n

private lemma sectionBound (hb : Bound T n H) (ha : a ≤ 3) (t : ℝ) :
    ‖sectionH H a t‖ ≤ amp T n a * (1+(2*π/(T-a)*t)^2)⁻¹ := by
  unfold sectionH amp
  rw [← div_eq_mul_inv, div_mul_eq_mul_div (2*π)]
  exact (hb _ (by simpa using ha)).trans (by simp)

private lemma sectionInt (hT : 10 ≤ T) (hs : analyticLeft H)
    (hb : Bound T n H) (ha : a ≤ 3) : Integrable (sectionH H a) := by
  have hu : 0 < T-a := by linarith
  exact ((integrable_inv_one_add_mul_sq (by positivity : 2*π/(T-a) ≠ 0)).const_mul
    (amp T n a)).mono' (sectionCont hs ha).aestronglyMeasurable (ae_of_all _ (sectionBound hb ha))

private lemma fourierCont (hT : 10 ≤ T) (hs : analyticLeft H)
    (hb : Bound T n H) (ha : a ≤ 3) : Continuous (𝓕 (sectionH H a)) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ (sectionInt hT hs hb ha)

private lemma fourierBound (hT : 10 ≤ T) (hs : analyticLeft H)
    (hb : Bound T n H) (ha : a ≤ 3) (x : ℝ) : ‖𝓕 (sectionH H a) x‖ ≤ env T n a := by
  have hu : 0 < T-a := by linarith
  have ht : 0 < T := by linarith
  refine (Real.norm_fourier_le_integral_norm _ _).trans ?_
  refine (integral_mono (sectionInt hT hs hb ha).norm
    ((integrable_inv_one_add_mul_sq (by positivity : 2*π/(T-a) ≠ 0)).const_mul (amp T n a))
    (sectionBound hb ha)).trans ?_
  rw [integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos (by positivity)]
  calc
    _ = env T n a / (2*T) := by unfold amp env; field_simp
    _ ≤ _ := div_le_self (by unfold env; positivity) (by linarith)

private lemma allLines (hT : 10 ≤ T) (hs : analyticLeft H)
    (hb : Bound T n H) (ha : a ≤ 3) (x : ℝ) :
    ‖𝓕 (sectionH H 0) x‖ ≤ env T n a * Real.exp (-(a*x)) := by
  rw [← shift hT hs hb x ha, norm_mul, Complex.norm_exp, mul_comm]
  simpa [neg_mul] using mul_le_mul_of_nonneg_right (fourierBound hT hs hb ha x)
    (Real.exp_pos (-(a*x))).le

private lemma support (hT : 10 ≤ T) (hn : 2 ≤ n) (hs : analyticLeft H)
    (hb : Bound T n H) {x : ℝ} (hx : x < 0) : 𝓕 (sectionH H 0) x = 0 := by
  have ht : 0 < T := by linarith
  have hlim : Tendsto (fun t : ℝ => T/T^6 * Real.exp (t*x)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.atTop_mul_const_of_neg hx)).const_mul (T/T^6)
  apply norm_eq_zero.mp
  refine le_antisymm (ge_of_tendsto hlim ?_) (norm_nonneg _)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht'
  have hu : 0 < T - -t := by linarith
  have hpow : (T/(T - -t))^n ≤ T/(T - -t) := by
    have hle : T/(T - -t) ≤ 1 := (div_le_one hu).mpr (by linarith)
    simpa using pow_le_pow_of_le_one (by positivity) hle (show 1 ≤ n by omega)
  have henv : env T n (-t) ≤ T/T^6 := by
    unfold env
    refine (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (T - -t)/T^6)).trans ?_
    exact le_of_eq (by field_simp)
  have h := allLines hT hs hb (a := -t) (by linarith) x
  rw [neg_mul, neg_neg] at h
  exact h.trans (mul_le_mul_of_nonneg_right henv (Real.exp_pos _).le)

private lemma supportClosed (hT : 10 ≤ T) (hn : 2 ≤ n) (hs : analyticLeft H)
    (hb : Bound T n H) {x : ℝ} (hx : x ≤ 0) : 𝓕 (sectionH H 0) x = 0 := by
  have hsub : Iio (0 : ℝ) ⊆ {y | 𝓕 (sectionH H 0) y = 0} :=
    fun _ hy => support hT hn hs hb hy
  have h := closure_minimal hsub (isClosed_eq
    (fourierCont hT hs hb (by norm_num)) (continuous_const (y := (0 : ℂ))))
  rw [closure_Iio] at h
  exact h hx

private lemma decayZero (hT : 10 ≤ T) (hn : 2 ≤ n) (hs : analyticLeft H)
    (hb : Bound T n H) (x : ℝ) :
    ‖𝓕 (sectionH H 0) x‖ ≤ env T n 3 * Real.exp (-(3 * |x|)) := by
  rcases le_total x 0 with hx | hx
  · rw [supportClosed hT hn hs hb hx, norm_zero]
    have ht : 0 < T := by linarith
    have hu : 0 < T-3 := by linarith
    unfold env
    positivity
  · rw [abs_of_nonneg hx]
    exact allLines hT hs hb le_rfl x

private lemma expInt : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ))]
  refine IntegrableOn.union ((integrableOn_exp_Iic 0).congr_fun ?_ measurableSet_Iic)
    ((integrableOn_exp_neg_Ioi 0).congr_fun ?_ measurableSet_Ioi)
  · intro x hx
    simp [abs_of_nonpos (mem_Iic.mp hx)]
  · intro x hx
    simp [abs_of_pos (mem_Ioi.mp hx)]

private lemma fourierInt (hT : 10 ≤ T) (hn : 2 ≤ n) (hs : analyticLeft H)
    (hb : Bound T n H)
    (ha : |a| < 1) : Integrable (𝓕 (sectionH H a)) := by
  have ha' : a ≤ 3 := by linarith [le_abs_self a]
  have ht : 0 < T := by linarith
  have hu : 0 < T-3 := by linarith
  refine (expInt.const_mul (env T n 3)).mono' (fourierCont hT hs hb ha').aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  have h := decayZero hT hn hs hb x
  rw [← shift hT hs hb x ha', norm_mul, Complex.norm_exp] at h
  refine (mul_le_mul_iff_right₀ (Real.exp_pos ((-(a : ℂ) * x).re))).mp
    (h.trans ?_)
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by unfold env; positivity)
  have hx : a*x ≤ |x| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ha.le
  simp
  linarith [abs_nonneg x]

private lemma realZero (he : realLeft H) (x : ℝ) :
    ((𝓕 (sectionH H 0) x).re : ℂ) = 𝓕 (sectionH H 0) x := by
  apply Complex.conj_eq_iff_re.mp
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_conj]
  refine Eq.trans ?_ (integral_neg_eq_self _ volume)
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  have hh : conj (sectionH H 0 t) = sectionH H 0 (-t) := by
    simpa [sectionH, Complex.star_def] using
      (he (((2*π*t : ℝ) : ℂ) * Complex.I) (by simp)).symm
  simp only [smul_eq_mul, map_neg, map_mul, hh, ← Complex.exp_conj, Complex.conj_ofReal,
    Complex.conj_I, mul_neg, Complex.ofReal_neg, neg_mul]

private lemma lapLine (hT : 10 ≤ T) (hn : 2 ≤ n) (hs : analyticLeft H) (he : realLeft H)
    (hb : Bound T n H)
    (ha : |a| < 1) (t : ℝ) :
    lap (fun x => (𝓕 (sectionH H 0) x).re) (a + ((2 * π * t : ℝ) : ℂ) * Complex.I) =
      sectionH H a t := by
  have ha' : a ≤ 3 := by linarith [le_abs_self a]
  refine Eq.trans ?_ ((sectionInt hT hs hb ha').fourierInv_fourier_eq (fourierInt hT hn hs hb ha)
    (sectionCont hs ha').continuousAt)
  rw [lap, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [realZero he, ← shift hT hs hb x ha', ← mul_assoc, ← Complex.exp_add, smul_eq_mul]
  congr 2
  push_cast
  ring

theorem inverse : ∀ T : ℝ, 10 ≤ T → ∀ n : ℕ, 2 ≤ n → ∀ H : ℂ → ℂ,
    analyticLeft H → realLeft H → Bound T n H →
    ∃ g : ℝ → ℝ, fast 3 g ∧ posSupp g ∧
      (∀ z : ℂ, |z.re| < 1 → lap g z = H z) ∧
      ∀ σ : ℝ, σ ≤ 3 → ∀ x : ℝ, |g x| ≤ env T n σ * Real.exp (-(σ*x)) := by
  intro T hT n hn H hs he hb
  have ht : 0 < T := by linarith
  have hu : 0 < T-3 := by linarith
  refine ⟨fun x => (𝓕 (sectionH H 0) x).re,
    ⟨Complex.continuous_re.comp (fourierCont hT hs hb (by norm_num)),
      env T n 3, by unfold env; positivity,
      fun x => (Complex.abs_re_le_norm _).trans (decayZero hT hn hs hb x)⟩, ?_, ?_, ?_⟩
  · intro x hx
    simp [support hT hn hs hb hx]
  · intro z hz
    have h := lapLine hT hn hs he hb hz (z.im / (2 * π))
    have hc : 2*π * (z.im / (2 * π)) = z.im := by
      field_simp
    rw [sectionH, hc, Complex.re_add_im] at h
    exact h
  · intro σ hσ x
    exact (Complex.abs_re_le_norm _).trans (allLines hT hs hb hσ x)

end Causal
