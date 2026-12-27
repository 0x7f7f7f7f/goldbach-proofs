import Conjectures.TriangleLogSaving.Ze01.Defs

noncomputable section
open MeasureTheory Filter Set FourierTransform
open scoped Topology ComplexConjugate Interval Real

namespace ZE

private def kernel (H : ℂ → ℂ) (x : ℝ) (z : ℂ) :=
  Complex.exp (-z * x) * H z

private def sectionH (H : ℂ → ℂ) (a t : ℝ) :=
  H (a + ((2 * π * t : ℝ) : ℂ) * Complex.I)

variable {H : ℂ → ℂ} {D a : ℝ}

private lemma kernelBound
    (hb : ∀ z : ℂ, |z.re| ≤ 2 → ‖H z‖ ≤ D / (1+z.im^2))
    (x t : ℝ) (ha : |a| ≤ 2) :
    ‖kernel H x (a + t * Complex.I)‖ ≤ Real.exp (2 * |x|) * (D / (1+t^2)) := by
  have hh := hb (a + t * Complex.I) (by simpa using ha)
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
    Complex.ofReal_re, mul_one, zero_mul, add_zero, zero_add] at hh
  rw [kernel, norm_mul, Complex.norm_exp]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) hh (norm_nonneg _) (Real.exp_pos _).le
  simp
  calc
    _ ≤ |a * x| := neg_le_abs _
    _ ≤ _ := by rw [abs_mul]; gcongr

private lemma verticalInt (hs : Strip H)
    (hb : ∀ z : ℂ, |z.re| ≤ 2 → ‖H z‖ ≤ D / (1+z.im^2))
    (x : ℝ) (ha : |a| ≤ 2) :
    Integrable (fun t : ℝ => kernel H x (a + t * Complex.I)) := by
  have hc : Continuous (fun t : ℝ => kernel H x (a + t * Complex.I)) := by
    rw [continuous_iff_continuousAt]
    intro t
    refine ContinuousAt.mul (by fun_prop : ContinuousAt
      (fun t : ℝ => Complex.exp (-(a + t * Complex.I) * x)) t) ?_
    exact (hs (a + t * Complex.I) (by simpa using (show |a| < 3 by linarith))).continuousAt.comp
      (f := fun t : ℝ => a + t * Complex.I) (by fun_prop)
  refine ((integrable_inv_one_add_sq.const_mul D).const_mul
    (Real.exp (2 * |x|))).mono' hc.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  simpa only [div_eq_mul_inv] using kernelBound hb x t ha

private lemma horizontalZero
    (hb : ∀ z : ℂ, |z.re| ≤ 2 → ‖H z‖ ≤ D / (1+z.im^2))
    (x : ℝ) (ha : |a| ≤ 2) {f : ℝ → ℝ} (hf : ∀ t, (f t)^2 = t^2) :
    Tendsto (fun t => ∫ u : ℝ in (0:ℝ)..a, kernel H x (u + f t * Complex.I))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ => D / (1+t^2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun t => le_add_of_nonneg_left
      (by norm_num : (0:ℝ) ≤ 1)) (tendsto_pow_atTop (by decide : 2 ≠ 0)))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _)
    (g := fun t => Real.exp (2 * |x|) * (D / (1+t^2)) * |a - 0|) ?_ ?_
  · intro t
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    have h : |u| ≤ |a| := by
      simpa using abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hu)
    simpa only [hf] using kernelBound hb x (f t) (h.trans ha)
  · simpa using (hlim.const_mul (Real.exp (2 * |x|))).mul_const |a - 0|

private lemma contour (hs : Strip H)
    (hb : ∀ z : ℂ, |z.re| ≤ 2 → ‖H z‖ ≤ D / (1+z.im^2))
    (x : ℝ) (ha : |a| ≤ 2) :
    (∫ t : ℝ, kernel H x (a + t * Complex.I)) =
      ∫ t : ℝ, kernel H x ((0 : ℝ) + t * Complex.I) := by
  have hneg := horizontalZero hb x ha (f := fun t => -t) (fun _ => neg_sq _)
  have hpos := horizontalZero hb x ha (f := id) (fun _ => rfl)
  have hv (b : ℝ) (hb' : |b| ≤ 2) :=
    intervalIntegral_tendsto_integral (verticalInt hs hb x hb') tendsto_neg_atTop_atBot tendsto_id
  have ht := (((hneg.sub hpos).add ((hv a ha).const_mul Complex.I)).sub
    ((hv 0 (by norm_num)).const_mul Complex.I))
  have hzero := tendsto_nhds_unique ht (b := (0 : ℂ)) (by
    refine tendsto_const_nhds.congr (fun t => ?_)
    symm
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (kernel H x)
      (-(t : ℂ) * Complex.I) (a + t * Complex.I) (by
        intro z hz
        have hza : z.re ∈ [[(0 : ℝ), a]] := by simpa using hz.1
        have hz' : |z.re| ≤ |a| := by simpa using abs_sub_left_of_mem_uIcc hza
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

private lemma shift (hs : Strip H)
    (hb : ∀ z : ℂ, |z.re| ≤ 2 → ‖H z‖ ≤ D / (1+z.im^2))
    (x : ℝ) (ha : |a| ≤ 2) :
    Complex.exp (-(a : ℂ) * x) * 𝓕 (sectionH H a) x = 𝓕 (sectionH H 0) x := by
  rw [scaled, contour hs hb x ha, ← scaled H x 0]
  simp

private lemma sectionCont (hs : Strip H) (ha : |a| ≤ 2) :
    Continuous (sectionH H a) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact (hs (a + ((2 * π * t : ℝ) : ℂ) * Complex.I)
    (by simpa using (show |a| < 3 by linarith))).continuousAt.comp
    (f := fun t : ℝ => a + ((2 * π * t : ℝ) : ℂ) * Complex.I) (by fun_prop)

private lemma sectionBound
    (hb : ∀ z : ℂ, |z.re| ≤ 2 → ‖H z‖ ≤ D / (1+z.im^2))
    (ha : |a| ≤ 2) (t : ℝ) :
    ‖sectionH H a t‖ ≤ D * (1+(2*π*t)^2)⁻¹ := by
  unfold sectionH
  rw [← div_eq_mul_inv]
  exact (hb _ (by simpa using ha)).trans (by simp)

private lemma sectionInt (hs : Strip H)
    (hb : ∀ z : ℂ, |z.re| ≤ 2 → ‖H z‖ ≤ D / (1+z.im^2))
    (ha : |a| ≤ 2) : Integrable (sectionH H a) :=
  ((integrable_inv_one_add_mul_sq (by positivity : 2*π ≠ 0)).const_mul D).mono'
    (sectionCont hs ha).aestronglyMeasurable (ae_of_all _ (sectionBound hb ha))

private lemma fourierCont (hs : Strip H)
    (hb : ∀ z : ℂ, |z.re| ≤ 2 → ‖H z‖ ≤ D / (1+z.im^2))
    (ha : |a| ≤ 2) : Continuous (𝓕 (sectionH H a)) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ (sectionInt hs hb ha)

private lemma fourierBound (hd : 0 < D) (hs : Strip H)
    (hb : ∀ z : ℂ, |z.re| ≤ 2 → ‖H z‖ ≤ D / (1+z.im^2))
    (ha : |a| ≤ 2) (x : ℝ) : ‖𝓕 (sectionH H a) x‖ ≤ D := by
  refine (Real.norm_fourier_le_integral_norm _ _).trans ?_
  refine (integral_mono (sectionInt hs hb ha).norm
    ((integrable_inv_one_add_mul_sq (by positivity : 2*π ≠ 0)).const_mul D)
    (sectionBound hb ha)).trans ?_
  rw [integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos (by positivity)]
  apply mul_le_of_le_one_right hd.le
  rw [div_le_iff₀ (by positivity)]
  linarith [Real.pi_pos]

private lemma decayZero (hd : 0 < D) (hs : Strip H)
    (hb : ∀ z : ℂ, |z.re| ≤ 2 → ‖H z‖ ≤ D / (1+z.im^2))
    (x : ℝ) : ‖𝓕 (sectionH H 0) x‖ ≤ D * Real.exp (-(2 * |x|)) := by
  obtain ⟨b,hb',hbx⟩ : ∃ b : ℝ, |b| ≤ 2 ∧ b*x = 2*|x| := by
    rcases le_total 0 x with hx | hx
    · exact ⟨2, by norm_num, by rw [abs_of_nonneg hx]⟩
    · exact ⟨-2, by norm_num, by rw [abs_of_nonpos hx]; ring⟩
  rw [← shift hs hb x hb', norm_mul, Complex.norm_exp, mul_comm]
  simpa [neg_mul, hbx] using
    (mul_le_mul_of_nonneg_right (fourierBound hd hs hb hb' x)
      (Real.exp_pos (-(2 * |x|))).le)

private lemma expInt : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ))]
  refine IntegrableOn.union ((integrableOn_exp_Iic 0).congr_fun ?_ measurableSet_Iic)
    ((integrableOn_exp_neg_Ioi 0).congr_fun ?_ measurableSet_Ioi)
  · intro x hx
    simp [abs_of_nonpos (mem_Iic.mp hx)]
  · intro x hx
    simp [abs_of_pos (mem_Ioi.mp hx)]

private lemma fourierInt (hd : 0 < D) (hs : Strip H)
    (hb : ∀ z : ℂ, |z.re| ≤ 2 → ‖H z‖ ≤ D / (1+z.im^2))
    (ha : |a| < 1) : Integrable (𝓕 (sectionH H a)) := by
  have ha' : |a| ≤ 2 := by linarith
  refine (expInt.const_mul D).mono' (fourierCont hs hb ha').aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  have h := decayZero hd hs hb x
  rw [← shift hs hb x ha', norm_mul, Complex.norm_exp] at h
  refine (mul_le_mul_iff_right₀ (Real.exp_pos ((-(a : ℂ) * x).re))).mp
    (h.trans ?_)
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hd.le
  have hx : a*x ≤ |x| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ha.le
  simp
  linarith

private lemma evenZero (he : RealEven H) (x : ℝ) :
    𝓕 (sectionH H 0) (-x) = 𝓕 (sectionH H 0) x := by
  rw [← Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_comp_neg]
  have h : (fun t => sectionH H 0 (-t)) = sectionH H 0 := by
    funext t
    simpa [sectionH] using he.1 (((2*π*t : ℝ) : ℂ) * Complex.I) (by simp)
  rw [h]

private lemma realZero (he : RealEven H) (x : ℝ) :
    ((𝓕 (sectionH H 0) x).re : ℂ) = 𝓕 (sectionH H 0) x := by
  apply Complex.conj_eq_iff_re.mp
  refine Eq.trans ?_ (evenZero he x)
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  have hh : conj (sectionH H 0 t) = sectionH H 0 t := by
    let z := ((2*π*t : ℝ) : ℂ) * Complex.I
    have hz : |z.re| < 3 := by simp [z]
    have hc : star z = -z := by simp [z]
    have h : star (H z) = H z := by rw [← he.2 z hz, hc, he.1 z hz]
    simpa [sectionH, Complex.star_def, z] using h
  simp only [smul_eq_mul, map_neg, map_mul, hh, ← Complex.exp_conj, Complex.conj_ofReal,
    Complex.conj_I, mul_neg, Complex.ofReal_neg, neg_mul]

private lemma lapLine (hd : 0 < D) (hs : Strip H) (he : RealEven H)
    (hb : ∀ z : ℂ, |z.re| ≤ 2 → ‖H z‖ ≤ D / (1+z.im^2))
    (ha : |a| < 1) (t : ℝ) :
    lap (fun x => (𝓕 (sectionH H 0) x).re) (a + ((2 * π * t : ℝ) : ℂ) * Complex.I) =
      sectionH H a t := by
  have ha' : |a| ≤ 2 := by linarith
  refine Eq.trans ?_ ((sectionInt hs hb ha').fourierInv_fourier_eq (fourierInt hd hs hb ha)
    (sectionCont hs ha').continuousAt)
  rw [lap, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [realZero he, ← shift hs hb x ha', ← mul_assoc, ← Complex.exp_add, smul_eq_mul]
  congr 2
  push_cast
  ring

theorem invert : ∃ C : ℝ, 0 < C ∧ ∀ (H : ℂ → ℂ) (D : ℝ), 0 < D → Strip H → RealEven H →
  (∀ z : ℂ, |z.re| ≤ 2 → ‖H z‖ ≤ D / (1+z.im^2)) →
  ∃ r : ℝ → ℝ, Continuous r ∧ sym r ∧ (∀ x, |r x| ≤ (C*D)*Real.exp (-(2*|x|))) ∧
    ∀ z : ℂ, |z.re| < 1 → lap r z = H z := by
  refine ⟨1, by norm_num, ?_⟩
  intro H D hd hs he hb
  refine ⟨fun x => (𝓕 (sectionH H 0) x).re,
    Complex.continuous_re.comp (fourierCont hs hb (by norm_num)), ?_, ?_, ?_⟩
  · intro x
    exact congrArg Complex.re (evenZero he x)
  · intro x
    rw [one_mul]
    exact (Complex.abs_re_le_norm _).trans (decayZero hd hs hb x)
  · intro z hz
    have h := lapLine hd hs he hb hz (z.im / (2 * π))
    have hc : 2*π * (z.im / (2 * π)) = z.im := by
      field_simp
    rw [sectionH, hc, Complex.re_add_im] at h
    exact h

end ZE
