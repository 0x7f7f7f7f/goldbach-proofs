import Conjectures.TriangleLogSaving.Zc03.Defs

/- Vertical contour and Fourier inversion adapted from ZE01 Inverse by allezgavin. -/
noncomputable section
open MeasureTheory Filter Set FourierTransform
open scoped Topology ComplexConjugate Interval Real

namespace ZC

private def kernel (H : ℂ → ℂ) (x : ℝ) (z : ℂ) :=
  Complex.exp (-z * x) * H z

private def sectionH (H : ℂ → ℂ) (a t : ℝ) :=
  H (a + ((2 * π * t : ℝ) : ℂ) * Complex.I)

variable {H : ℂ → ℂ} {D a b : ℝ}

private lemma kernelBound
    (hb : ∀ z : ℂ, |z.re| < b → ‖H z‖ ≤ D / (1+z.im^2))
    (x t : ℝ) (ha : |a| < b) :
    ‖kernel H x (a + t * Complex.I)‖ ≤ Real.exp (b * |x|) * (D / (1+t^2)) := by
  have hh := hb (a + t * Complex.I) (by simpa using ha)
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
    Complex.ofReal_re, mul_one, zero_mul, add_zero, zero_add] at hh
  rw [kernel, norm_mul, Complex.norm_exp]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) hh (norm_nonneg _) (Real.exp_pos _).le
  simp
  calc
    _ ≤ |a * x| := neg_le_abs _
    _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right ha.le (abs_nonneg _)

private lemma verticalInt (hs : Strip b H)
    (hb : ∀ z : ℂ, |z.re| < b → ‖H z‖ ≤ D / (1+z.im^2))
    (x : ℝ) (ha : |a| < b) :
    Integrable (fun t : ℝ => kernel H x (a + t * Complex.I)) := by
  have hc : Continuous (fun t : ℝ => kernel H x (a + t * Complex.I)) := by
    rw [continuous_iff_continuousAt]
    intro t
    refine ContinuousAt.mul (by fun_prop : ContinuousAt
      (fun t : ℝ => Complex.exp (-(a + t * Complex.I) * x)) t) ?_
    exact (hs (a + t * Complex.I) (by simpa using ha)).continuousAt.comp
      (f := fun t : ℝ => a + t * Complex.I) (by fun_prop)
  refine ((integrable_inv_one_add_sq.const_mul D).const_mul
    (Real.exp (b * |x|))).mono' hc.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  simpa only [div_eq_mul_inv] using kernelBound hb x t ha

private lemma horizontalZero
    (hb : ∀ z : ℂ, |z.re| < b → ‖H z‖ ≤ D / (1+z.im^2))
    (x : ℝ) (ha : |a| < b) {f : ℝ → ℝ} (hf : ∀ t, (f t)^2 = t^2) :
    Tendsto (fun t => ∫ u : ℝ in (0:ℝ)..a, kernel H x (u + f t * Complex.I))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ => D / (1+t^2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun t => le_add_of_nonneg_left
      (by norm_num : (0:ℝ) ≤ 1)) (tendsto_pow_atTop (by decide : 2 ≠ 0)))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _)
    (g := fun t => Real.exp (b * |x|) * (D / (1+t^2)) * |a - 0|) ?_ ?_
  · intro t
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    have h : |u| ≤ |a| := by
      simpa using abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hu)
    simpa only [hf] using kernelBound hb x (f t) (h.trans_lt ha)
  · simpa using (hlim.const_mul (Real.exp (b * |x|))).mul_const |a - 0|

private lemma contour (hs : Strip b H)
    (hb : ∀ z : ℂ, |z.re| < b → ‖H z‖ ≤ D / (1+z.im^2))
    (x : ℝ) (ha : |a| < b) :
    (∫ t : ℝ, kernel H x (a + t * Complex.I)) =
      ∫ t : ℝ, kernel H x ((0 : ℝ) + t * Complex.I) := by
  have hneg := horizontalZero hb x ha (f := fun t => -t) (fun _ => neg_sq _)
  have hpos := horizontalZero hb x ha (f := id) (fun _ => rfl)
  have hv (c : ℝ) (hb' : |c| < b) :=
    intervalIntegral_tendsto_integral (verticalInt hs hb x hb') tendsto_neg_atTop_atBot tendsto_id
  have ht := (((hneg.sub hpos).add ((hv a ha).const_mul Complex.I)).sub
    ((hv 0 (by rw [abs_zero]; exact (abs_nonneg _).trans_lt ha)).const_mul Complex.I))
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

private lemma shift (hs : Strip b H)
    (hb : ∀ z : ℂ, |z.re| < b → ‖H z‖ ≤ D / (1+z.im^2))
    (x : ℝ) (ha : |a| < b) :
    Complex.exp (-(a : ℂ) * x) * 𝓕 (sectionH H a) x = 𝓕 (sectionH H 0) x := by
  rw [scaled, contour hs hb x ha, ← scaled H x 0]
  simp

private lemma sectionCont (hs : Strip b H) (ha : |a| < b) :
    Continuous (sectionH H a) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact (hs (a + ((2 * π * t : ℝ) : ℂ) * Complex.I)
    (by simpa using ha)).continuousAt.comp
    (f := fun t : ℝ => a + ((2 * π * t : ℝ) : ℂ) * Complex.I) (by fun_prop)

private lemma sectionBound
    (hb : ∀ z : ℂ, |z.re| < b → ‖H z‖ ≤ D / (1+z.im^2))
    (ha : |a| < b) (t : ℝ) :
    ‖sectionH H a t‖ ≤ D * (1+(2*π*t)^2)⁻¹ := by
  unfold sectionH
  rw [← div_eq_mul_inv]
  exact (hb _ (by simpa using ha)).trans (by simp)

private lemma sectionInt (hs : Strip b H)
    (hb : ∀ z : ℂ, |z.re| < b → ‖H z‖ ≤ D / (1+z.im^2))
    (ha : |a| < b) : Integrable (sectionH H a) :=
  ((integrable_inv_one_add_mul_sq (by positivity : 2*π ≠ 0)).const_mul D).mono'
    (sectionCont hs ha).aestronglyMeasurable (ae_of_all _ (sectionBound hb ha))

private lemma fourierCont (hs : Strip b H)
    (hb : ∀ z : ℂ, |z.re| < b → ‖H z‖ ≤ D / (1+z.im^2))
    (ha : |a| < b) : Continuous (𝓕 (sectionH H a)) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ (sectionInt hs hb ha)

private def bell (y : ℝ) := Real.exp (-1 * y^2)

private def env (g y : ℝ) := Real.exp 4 * (bell (y + -g) + bell (y + g))

private def budget := |(2 * π)⁻¹| * (Real.exp 4 * (√π + √π))

private lemma budgetPos : 0 < budget := by unfold budget; positivity

private lemma bellInt : Integrable bell := integrable_exp_neg_mul_sq one_pos

private lemma envInt (g : ℝ) : Integrable (env g) :=
  ((bellInt.comp_add_right (-g)).add (bellInt.comp_add_right g)).const_mul _

private lemma envTotal (g : ℝ) :
    (∫ y : ℝ, env g (2 * π * y)) = budget := by
  rw [Measure.integral_comp_mul_left (env g), smul_eq_mul]
  have hb : (∫ x, bell x) = √π := by simpa [bell] using integral_gaussian 1
  unfold env budget
  rw [integral_const_mul, integral_add (bellInt.comp_add_right (-g)) (bellInt.comp_add_right g),
    integral_add_right_eq_self bell, integral_add_right_eq_self bell, hb]

private lemma envBound (g y : ℝ) :
    env g y ≤ (Real.exp 4 * (2 * Real.exp (g^2))) * Real.exp (-(1/2) * y^2) := by
  rw [env, mul_assoc, mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [two_mul]
  exact add_le_add (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (y - 2*g)] :
    -1 * (y + -g)^2 ≤ g^2 + -(1/2) * y^2))
    (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (y + 2*g)] :
    -1 * (y + g)^2 ≤ g^2 + -(1/2) * y^2))

private lemma rationalBound (g : ℝ) :
    ∃ D : ℝ, ∀ y, env g y ≤ D / (1 + y^2) := by
  refine ⟨(Real.exp 4 * (2 * Real.exp (g^2))) * 2, fun y => (envBound g y).trans ?_⟩
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [neg_mul, Real.exp_neg, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.add_one_le_exp ((1/2)*y^2)]

private lemma envSection {g : ℝ}
    (hm : ∀ z : ℂ, |z.re| < b → ‖H z‖ ≤ env g z.im)
    (ha : |a| < b) (t : ℝ) :
    ‖sectionH H a t‖ ≤ env g (2*π*t) := by
  unfold sectionH
  exact (hm _ (by simpa using ha)).trans (by simp)

private lemma moments (hs : Strip b H) {g : ℝ}
    (hm : ∀ z : ℂ, |z.re| < b → ‖H z‖ ≤ env g z.im)
    (ha : |a| < b) (n : ℕ) :
    Integrable (fun t => ‖t‖^n * ‖sectionH H a t‖) := by
  have hh := (integrable_rpow_mul_exp_neg_mul_sq (show 0 < (1/2:ℝ) * (2*π)^2 by positivity)
    (show (-1:ℝ) < n by linarith [Nat.cast_nonneg (α := ℝ) n])).norm
  simp only [Real.rpow_natCast, norm_mul, norm_pow, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at hh
  refine (hh.const_mul (Real.exp 4 * (2 * Real.exp (g^2)))).mono'
    (Continuous.aestronglyMeasurable (by have := sectionCont hs ha; fun_prop))
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (envSection hm ha t).trans ((envBound g _).trans ?_)
  rw [mul_pow, ← mul_assoc (-(1/2:ℝ)), neg_mul (1/2:ℝ)]

private lemma uniformBound (hs : Strip b H) {g : ℝ}
    (hm : ∀ z : ℂ, |z.re| < b → ‖H z‖ ≤ env g z.im)
    (hb : ∀ z : ℂ, |z.re| < b → ‖H z‖ ≤ D / (1+z.im^2))
    (ha : |a| < b) (x : ℝ) : ‖𝓕 (sectionH H a) x‖ ≤ budget := by
  refine (Real.norm_fourier_le_integral_norm _ _).trans ?_
  rw [← envTotal g]
  exact integral_mono (sectionInt hs hb ha).norm
    ((integrable_comp_mul_left_iff (env g) (show 2*π ≠ 0 by positivity)).mpr (envInt g))
    (envSection hm ha)

variable {c g : ℝ}

private lemma decayZero (hc : 1 < c) (hcb : c < b) (hs : Strip b H)
    (hm : ∀ z : ℂ, |z.re| < b → ‖H z‖ ≤ env g z.im)
    (hb : ∀ z : ℂ, |z.re| < b → ‖H z‖ ≤ D / (1+z.im^2))
    (x : ℝ) : ‖𝓕 (sectionH H 0) x‖ ≤ budget * Real.exp (-(c * |x|)) := by
  obtain ⟨u,hu,hux⟩ : ∃ u : ℝ, |u| < b ∧ u*x = c*|x| := by
    rcases le_total 0 x with hx | hx
    · exact ⟨c, by rw [abs_of_pos (by linarith)]; exact hcb, by rw [abs_of_nonneg hx]⟩
    · exact ⟨-c, by rw [abs_neg, abs_of_pos (by linarith)]; exact hcb,
        by rw [abs_of_nonpos hx]; ring⟩
  rw [← shift hs hb x hu, norm_mul, Complex.norm_exp, mul_comm]
  simpa [neg_mul, hux] using
    (mul_le_mul_of_nonneg_right (uniformBound hs hm hb hu x)
      (Real.exp_pos (-(c * |x|))).le)

private lemma expInt : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ))]
  refine IntegrableOn.union ((integrableOn_exp_Iic 0).congr_fun ?_ measurableSet_Iic)
    ((integrableOn_exp_neg_Ioi 0).congr_fun ?_ measurableSet_Ioi)
  · intro x hx
    simp [abs_of_nonpos (mem_Iic.mp hx)]
  · intro x hx
    simp [abs_of_pos (mem_Ioi.mp hx)]

private lemma fourierInt (hc : 1 < c) (hcb : c < b) (hs : Strip b H)
    (hm : ∀ z : ℂ, |z.re| < b → ‖H z‖ ≤ env g z.im)
    (hb : ∀ z : ℂ, |z.re| < b → ‖H z‖ ≤ D / (1+z.im^2))
    (ha : |a| < 1/2) : Integrable (𝓕 (sectionH H a)) := by
  have ha' : |a| < b := by linarith
  refine (((integrable_comp_mul_left_iff _ (show (1/2:ℝ) ≠ 0 by norm_num)).mpr expInt).const_mul budget).mono' (fourierCont hs hb ha').aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  have h := decayZero hc hcb hs hm hb x
  rw [← shift hs hb x ha', norm_mul, Complex.norm_exp] at h
  refine (mul_le_mul_iff_right₀ (Real.exp_pos ((-(a : ℂ) * x).re))).mp
    (h.trans ?_)
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) budgetPos.le
  have hx : a*x ≤ (1/2) * |x| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ha.le (abs_nonneg _)
  simp [abs_mul]
  nlinarith [mul_le_mul_of_nonneg_right hc.le (abs_nonneg x)]

private lemma evenZero (hpos : 0 < b) (he : RealEven b H) (x : ℝ) :
    𝓕 (sectionH H 0) (-x) = 𝓕 (sectionH H 0) x := by
  rw [← Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_comp_neg]
  have h : (fun t => sectionH H 0 (-t)) = sectionH H 0 := by
    funext t
    simpa [sectionH] using he.1 (((2*π*t : ℝ) : ℂ) * Complex.I) (by simpa using hpos)
  rw [h]

private lemma realZero (hpos : 0 < b) (he : RealEven b H) (x : ℝ) :
    ((𝓕 (sectionH H 0) x).re : ℂ) = 𝓕 (sectionH H 0) x := by
  apply Complex.conj_eq_iff_re.mp
  refine Eq.trans ?_ (evenZero hpos he x)
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  have hh : conj (sectionH H 0 t) = sectionH H 0 t := by
    let z := ((2*π*t : ℝ) : ℂ) * Complex.I
    have hz : |z.re| < b := by simpa [z] using hpos
    have hc : star z = -z := by simp [z]
    have h : star (H z) = H z := by rw [← he.2 z hz, hc, he.1 z hz]
    simpa [sectionH, Complex.star_def, z] using h
  simp only [smul_eq_mul, map_neg, map_mul, hh, ← Complex.exp_conj, Complex.conj_ofReal,
    Complex.conj_I, mul_neg, Complex.ofReal_neg, neg_mul]

private lemma lapLine (hc : 1 < c) (hcb : c < b) (hs : Strip b H)
    (hm : ∀ z : ℂ, |z.re| < b → ‖H z‖ ≤ env g z.im) (he : RealEven b H)
    (hb : ∀ z : ℂ, |z.re| < b → ‖H z‖ ≤ D / (1+z.im^2))
    (ha : |a| < 1/2) (t : ℝ) :
    lap (fun x => (𝓕 (sectionH H 0) x).re) (a + ((2 * π * t : ℝ) : ℂ) * Complex.I) =
      sectionH H a t := by
  have ha' : |a| < b := by linarith
  refine Eq.trans ?_ ((sectionInt hs hb ha').fourierInv_fourier_eq (fourierInt hc hcb hs hm hb ha)
    (sectionCont hs ha').continuousAt)
  rw [lap, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [realZero (by linarith) he, ← shift hs hb x ha', ← mul_assoc, ← Complex.exp_add, smul_eq_mul]
  congr 2
  push_cast
  ring

private lemma packetBound (g : ℝ) (z : ℂ) (hz : |z.re| ≤ 2) :
    ‖packet g z‖ ≤ env g z.im := by
  have hz2 : z.re^2 ≤ 4 := by nlinarith [(abs_le.mp hz).1, (abs_le.mp hz).2]
  rw [packet, env, mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Complex.norm_exp, bell, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    simp [pow_two, Complex.mul_re, atI]
    nlinarith
  · rw [Complex.norm_exp, bell, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    simp [pow_two, Complex.mul_re, atI]
    nlinarith

private lemma packetSym (g : ℝ) : RealEven b (packet g) := by
  constructor
  · intro z _
    rw [packet, packet, show -z - atI g = -(z + atI g) by ring,
      show -z + atI g = -(z - atI g) by ring, neg_sq, neg_sq, add_comm]
  · intro z _
    simp only [packet, Complex.star_def, map_add, ← Complex.exp_conj, map_pow, map_sub,
      atI, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, sub_neg_eq_add, ← sub_eq_add_neg]
    exact add_comm _ _

theorem inverse {a b : ℝ} (ha : 1 < a) (hab : a < b) (h2 : b ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : ℝ) (P : ℂ → ℂ), Strip b P → RealEven b P →
    (∀ z : ℂ, |z.re| < b → ‖P z‖ ≤ 1) →
    ∃ r : ℝ → ℝ, (∀ l : ℕ, ContDiff ℝ l r) ∧ sym r ∧
      (∀ x, |r x| ≤ C * Real.exp (-(a*|x|))) ∧
      ∀ z : ℂ, |z.re| < 1/2 → lap r z = P z * packet g z := by
  refine ⟨budget, budgetPos, ?_⟩
  intro g P hP hp he
  let H := fun z => P z * packet g z
  have hs : Strip b H := by
    intro z hz
    refine (hP z hz).mul ?_
    unfold packet
    fun_prop
  have hsym : RealEven b H := by
    constructor
    · intro z hz
      simp only [H, hp.1 z hz, (packetSym (b := b) g).1 z hz]
    · intro z hz
      simp only [H, hp.2 z hz, (packetSym (b := b) g).2 z hz, star_mul, mul_comm]
  have hm : ∀ z : ℂ, |z.re| < b → ‖H z‖ ≤ env g z.im := by
    intro z hz
    rw [show H z = P z * packet g z from rfl, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (he z hz)).trans
      (packetBound g z (hz.le.trans h2))
  obtain ⟨D,hD⟩ := rationalBound g
  have hb : ∀ z : ℂ, |z.re| < b → ‖H z‖ ≤ D / (1+z.im^2) :=
    fun z hz => (hm z hz).trans (hD _)
  have hpos : 0 < b := by linarith
  refine ⟨fun x => (𝓕 (sectionH H 0) x).re, ?_, ?_, ?_, ?_⟩
  · intro l
    have hf := Real.contDiff_fourier (f := sectionH H 0) (N := l)
      (fun n _ => moments hs hm (by simpa using hpos) n)
    exact Complex.reCLM.contDiff.comp hf
  · intro x
    exact congrArg Complex.re (evenZero hpos hsym x)
  · intro x
    exact (Complex.abs_re_le_norm _).trans (decayZero ha hab hs hm hb x)
  · intro z hz
    have h := lapLine ha hab hs hm hsym hb hz (z.im / (2 * π))
    have hc : 2*π * (z.im / (2 * π)) = z.im := by
      field_simp
    rw [sectionH, hc, Complex.re_add_im] at h
    exact h

end ZC
