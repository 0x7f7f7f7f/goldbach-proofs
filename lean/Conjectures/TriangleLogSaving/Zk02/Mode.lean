import Conjectures.TriangleLogSaving.Zk02.Defs

/- Fourier normalization and continuity follow the conventions in ZE01.Inverse by allezgavin. -/
noncomputable section
open MeasureTheory ZE FourierTransform
open scoped Real ComplexConjugate ContDiff
namespace StableZ

/- Compare the two Fourier transforms against compactly supported smooth tests. -/
private lemma ft_ae {f : ℝ → ℂ} (hi : Integrable f) (h2 : MemLp f 2) :
    ∀ᵐ x, (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) x = 𝓕 f x := by
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hi
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure ℝ))).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro g hg hg'
  have h₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg'.comp_left rfl
  have h₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let φ := h₁.toSchwartzMap h₂
  calc
    _ = Lp.toTemperedDistribution (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) φ := by simp [φ]
    _ = ∫ x, 𝓕 (⇑φ) x • f x := by
      rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
        Lp.toTemperedDistribution_apply, SchwartzMap.fourier_coe]
      exact integral_congr_ae (h2.coeFn_toLp.mono fun x hx => by simp only [hx])
    _ = ∫ x, φ x • 𝓕 f x := by
      simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
        Real.continuous_fourierChar continuous_inner (φ.integrable (μ := volume)) hi)
    _ = _ := by simp [φ]

private lemma energy (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (∫ x, ‖u x‖ ^ 2) = ‖u‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_pow]
  have h := L2.inner_def (𝕜 := ℂ) u u
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  simpa using h.symm

private lemma plancherel {f : ℝ → ℂ} (hi : Integrable f) (h2 : MemLp f 2) :
    (∫ x, ‖𝓕 f x‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  calc
    _ = ∫ x, ‖(𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) x‖ ^ 2 :=
      integral_congr_ae ((ft_ae hi h2).mono fun x hx => by simp only [hx])
    _ = ∫ x, ‖(h2.toLp f) x‖ ^ 2 := by rw [energy, energy, Lp.norm_fourier_eq]
    _ = _ := integral_congr_ae (h2.coeFn_toLp.mono fun x hx => by simp only [hx])

private def window (g : ℝ → ℂ) := (Set.Ioc (-1 : ℝ) 1).indicator g

private theorem window_int {g : ℝ → ℂ} (hg : Continuous g) :
    Integrable (window g) := by
  rw [window, integrable_indicator_iff measurableSet_Ioc]
  exact (hg.integrableOn_Icc (μ := volume)).mono_set Set.Ioc_subset_Icc_self

private def spec (g : ℝ → ℂ) (x : ℝ) :=
  ∫ t in Set.Ioc (-1 : ℝ) 1, g t * Complex.exp (Complex.I * x * t)

private lemma spec_eq (g : ℝ → ℂ) (x : ℝ) :
    spec g x = 𝓕 (window g) ((-2*π)⁻¹ * x) := by
  rw [spec, ← integral_indicator measurableSet_Ioc, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only [window, smul_eq_mul]
  by_cases h : t ∈ Set.Ioc (-1 : ℝ) 1
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_comm (g t)]
    congr 2
    rw [show -2*π*t*((-2*π)⁻¹*x) = x*t by field_simp]
    push_cast
    ring
  · simp [h]

private lemma spec_cont {g : ℝ → ℂ} (hg : Continuous g) :
    Continuous (spec g) := by
  have h : Continuous (𝓕 (window g)) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ (window_int hg)
  exact (funext (spec_eq g)) ▸ h.comp (continuous_const.mul continuous_id')

private lemma spec_energy {g : ℝ → ℂ} (hg : Continuous g) :
    (∫ x, ‖spec g x‖ ^ 2) = 2*π * ∫ t in (-1 : ℝ)..1, ‖g t‖ ^ 2 := by
  have hi := window_int hg
  have hs : (fun x => ‖window g x‖ ^ 2) =
      (Set.Ioc (-1 : ℝ) 1).indicator (fun x => ‖g x‖ ^ 2) := by
    ext x
    by_cases hx : x ∈ Set.Ioc (-1 : ℝ) 1 <;> simp [window, hx]
  have h2 : MemLp (window g) 2 := by
    rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable, hs]
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact ((hg.norm.pow 2).integrableOn_Icc (μ := volume)).mono_set Set.Ioc_subset_Icc_self
  simp_rw [spec_eq]
  rw [Measure.integral_comp_mul_left (fun x => ‖𝓕 (window g) x‖ ^ 2),
    plancherel hi h2, hs, integral_indicator measurableSet_Ioc,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    inv_inv, neg_mul, abs_neg, abs_of_pos (by positivity), smul_eq_mul]

private def profile (t : ℝ) : ℂ := Real.cos (π*t/2)
private def slope (t : ℝ) : ℂ := (-Real.sin (π*t/2) * (π/2) : ℝ)

private lemma profile_energy : (∫ x, K x) = 2*π := by
  change (∫ x, ‖spec profile x‖ ^ 2) = _
  rw [spec_energy (by unfold profile; fun_prop)]
  have h := intervalIntegral.integral_comp_mul_left (a := -1) (b := 1)
    (fun x => Real.cos x ^ 2) (show π/2 ≠ 0 by positivity)
  rw [integral_cos_sq] at h
  simp only [profile, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    show ∀ t, π*t/2 = π/2*t by intro t; ring]
  rw [h, mul_one, mul_neg_one, Real.cos_neg, Real.cos_pi_div_two]
  simp only [smul_eq_mul]
  field_simp
  ring

private lemma slope_energy : (∫ x, ‖spec slope x‖ ^ 2) = 2*π * (π^2/4) := by
  rw [spec_energy (by unfold slope; fun_prop)]
  have h := intervalIntegral.integral_comp_mul_left (a := -1) (b := 1)
    (fun x => Real.sin x ^ 2) (show π/2 ≠ 0 by positivity)
  rw [integral_sin_sq] at h
  simp only [slope, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, neg_sq,
    show ∀ t, π*t/2 = π/2*t by intro t; ring]
  rw [intervalIntegral.integral_mul_const, h, mul_one, mul_neg_one, Real.cos_neg,
    Real.cos_pi_div_two]
  simp only [smul_eq_mul]
  field_simp
  ring

private lemma profile_deriv (t : ℝ) : HasDerivAt profile (slope t) t := by
  have h : HasDerivAt (fun y => π*y/2) (π/2) t := by
    simpa using (((hasDerivAt_id' t).const_mul π).div_const 2)
  exact h.cos.ofReal_comp

private lemma spec_deriv (x : ℝ) : spec slope x = -(Complex.I * x * wave x) := by
  let c := Complex.I * x
  let e := fun t : ℝ => Complex.exp (c * t)
  have hd (t : ℝ) : HasDerivAt e (e t * c) t := by
    have he : HasDerivAt (fun y : ℝ => c * y) c t := by
      simpa using ((hasDerivAt_id' t).ofReal_comp.const_mul c)
    exact he.cexp
  have he : Continuous (fun t => e t * c) := (continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)).mul continuous_const
  have hs : Continuous slope := by unfold slope; fun_prop
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -1) (b := 1)
    (u := e) (u' := fun t => e t * c) (v := profile) (v' := slope)
    (fun t _ => hd t) (fun t _ => profile_deriv t)
    (he.intervalIntegrable _ _) (hs.intervalIntegrable _ _)
  have h₁ : profile 1 = 0 := by simp [profile, Real.cos_pi_div_two]
  have h₂ : profile (-1) = 0 := by simp [profile, neg_div, Real.cos_pi_div_two]
  rw [h₁, h₂, mul_zero, mul_zero, sub_zero, zero_sub,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at h
  change (∫ t in Set.Ioc (-1 : ℝ) 1, slope t * e t) =
    -(c * ∫ t in Set.Ioc (-1 : ℝ) 1, profile t * e t)
  rw [← integral_const_mul]
  simp_rw [mul_comm (slope _), h, show ∀ t, e t * c * profile t = c * (profile t * e t) by
    intro t; ring]

private lemma second : (∫ x : ℝ, x^2*K x) = (π^2/4) * ∫ x, K x := by
  have hp (x : ℝ) : x^2 * K x = ‖spec slope x‖ ^ 2 := by
    rw [spec_deriv, norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, K]
  simp_rw [hp, slope_energy, profile_energy]
  ring

private lemma even_kernel : sym K := by
  intro x
  have hx : wave (-x) = conj (wave x) := by
    rw [wave, wave, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [Complex.ofReal_neg, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
      Complex.conj_I, mul_neg, neg_mul]
  rw [K, K, hx, RCLike.norm_conj]

private lemma kernel_bound (x : ℝ) : K x ≤ 4 := by
  have hw : ‖wave x‖ ≤ 2 := by
    unfold wave
    refine (norm_setIntegral_le_of_norm_le_const (C := 1)
      (measure_Ioc_lt_top) (fun t _ => ?_)).trans ?_
    · rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
      simp [Complex.mul_re, Complex.mul_im, Real.abs_cos_le_one]
    · norm_num [Real.volume_real_Ioc]
  unfold K
  nlinarith [norm_nonneg (wave x)]

theorem mode : Continuous K ∧ (∀ x, 0 ≤ K x) ∧ sym K ∧ (∀ x, K x ≤ 4) ∧
    Integrable K ∧ Integrable (fun x => x^2*K x) ∧ 0 < (∫ x, K x) ∧
    (∫ x : ℝ, x^2*K x) = (π^2/4) * ∫ x, K x := by
  have hm : 0 < ∫ x, K x := by rw [profile_energy]; positivity
  have hs : 0 < ∫ x : ℝ, x^2 * K x := by rw [second]; positivity
  have hc : Continuous wave := spec_cont (g := profile) (by unfold profile; fun_prop)
  exact ⟨hc.norm.pow 2, fun _ => sq_nonneg _, even_kernel, kernel_bound,
    Integrable.of_integral_ne_zero hm.ne', Integrable.of_integral_ne_zero hs.ne', hm, second⟩

end StableZ
