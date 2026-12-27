import Conjectures.TriangleLogSaving.Ze02.Basic

noncomputable section
open Set Filter Complex
open scoped Topology
namespace GridStability

private lemma axis_limit :
    Tendsto (fun y : ℝ => I * (y : ℂ)) (𝓝[≠] 1) (𝓝[≠] I) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hh : Continuous (fun y : ℝ => I * (y : ℂ)) := by fun_prop
    simpa using (hh.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := {(1 : ℝ)}ᶜ))
  · filter_upwards [self_mem_nhdsWithin] with y hy
    change y ≠ 1 at hy
    change I * (y : ℂ) ≠ I
    exact fun he => hy (by simpa [mul_im] using congrArg Complex.im he)

private lemma sqrt_pos_real {x : ℝ} (hx : 0 < x) :
    Complex.sqrt x = (Real.sqrt x : ℂ) := by
  rw [sqrt_eq_real_add_ite]
  rw [Complex.norm_of_nonneg hx.le, ofReal_re, show (x+x)/2 = x by ring, sub_self]
  simp

private lemma axis_eq {W : ℝ → ℝ} (he : ∀ x : ℝ, axis W (-x) = axis W x)
    {y : ℝ} (hy : 0 < y) :
    pulse W (-1 / (I * y)) = Complex.sqrt (-I * (I * y)) * pulse W (I * y) := by
  let t := Real.log y / 2
  have ht : Real.exp (2*t) = y := by unfold t; rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log hy]
  have hneg : I * (Real.exp (2 * -t):ℂ) = -1 / (I * y) := by
    rw [mul_neg, Real.exp_neg, ht, ofReal_inv]
    have hn := ofReal_ne_zero.mpr hy.ne'
    field_simp
    simp
  have hroot : Real.sqrt y = Real.exp t := by
    rw [← ht, two_mul, Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos t).le]
  have h := he t
  rw [axis, axis, hneg, ht] at h
  rw [neg_mul, ← mul_assoc, I_mul_I, neg_one_mul, neg_neg, sqrt_pos_real hy, hroot]
  apply mul_left_cancel₀ (ofReal_ne_zero.mpr (Real.exp_pos (-t/2)).ne')
  rw [h, ← mul_assoc, ← ofReal_mul, ← Real.exp_add, show -t/2 + t = t/2 by ring]

private lemma inv_pos_im {z : ℂ} (hz : 0 < z.im) : 0 < (-1/z).im := by
  have hn : z ≠ 0 := ne_of_apply_ne im (by simpa using hz.ne')
  rw [neg_div, one_div, neg_im, inv_im, neg_div, neg_neg]
  exact div_pos hz (normSq_pos.mpr hn)

private lemma reflected {W : ℝ → ℝ} (ha : AnalyticOnNhd ℂ (pulse W) {z : ℂ | 0 < z.im})
    (he : ∀ x : ℝ, axis W (-x) = axis W x) {z : ℂ} (hz : 0 < z.im) :
    pulse W (-1/z) = Complex.sqrt (-I*z) * pulse W z := by
  have hl : AnalyticOnNhd ℂ (fun z => pulse W (-1/z)) {z : ℂ | 0 < z.im} := by
    refine DifferentiableOn.analyticOnNhd ?_ (isOpen_lt continuous_const continuous_im)
    intro w hw
    have hn : w ≠ 0 := ne_of_apply_ne im (by simpa using (show 0 < w.im from hw).ne')
    exact ((ha _ (inv_pos_im hw)).differentiableAt.comp w
      (differentiableAt_const _ |>.div differentiableAt_id hn)).differentiableWithinAt
  have hr : AnalyticOnNhd ℂ (fun z => Complex.sqrt (-I*z) * pulse W z)
      {z : ℂ | 0 < z.im} := by
    refine DifferentiableOn.analyticOnNhd ?_ (isOpen_lt continuous_const continuous_im)
    intro w hw
    have hsl : -I*w ∈ slitPlane := mem_slitPlane_iff.mpr (.inl (by simpa [neg_mul] using
      (show 0 < w.im from hw)))
    exact (((differentiableAt_id.const_mul (-I)).cpow_const hsl).mul
      (ha w hw).differentiableAt).differentiableWithinAt
  refine hl.eqOn_of_preconnected_of_frequently_eq hr (convex_halfSpace_im_gt 0).isPreconnected
    (z₀ := I) (by simp) ?_ hz
  apply axis_limit.frequently
  apply Eventually.frequently
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with y hy
  exact axis_eq he hy

theorem dual_of_axis {W : ℝ → ℝ}
    (hc : ContinuousOn (pulse W) {z : ℂ | 0 ≤ z.im})
    (ha : AnalyticOnNhd ℂ (pulse W) {z : ℂ | 0 < z.im})
    (he : ∀ x : ℝ, axis W (-x) = axis W x) :
    dual (profile W) := by
  intro x hx
  let z := fun t : ℝ => (x:ℂ) + I * t
  have ht : Tendsto z (𝓝[>] 0) (𝓝 (x:ℂ)) := by
    have hz : Continuous z := by unfold z; fun_prop
    simpa [z] using (hz.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hpos {t : ℝ} (hp : 0 < t) : 0 < (z t).im := by simpa [z] using hp
  have hr := (hc x (by simp)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht, (eventually_mem_nhdsWithin).mono fun t ht => (hpos ht).le⟩)
  have hn := ofReal_ne_zero.mpr hx.ne'
  have hi := (hc (-1/x) (by simp [neg_div, one_div, inv_im])).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div ht hn,
      (eventually_mem_nhdsWithin).mono fun t ht => (inv_pos_im (hpos ht)).le⟩)
  have hs : -I*x ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr (by simp [hx.ne']))
  have hroot : Tendsto (fun t => Complex.sqrt (-I*z t)) (𝓝[>] 0) (𝓝 (Complex.sqrt (-I*x))) :=
    (ht.const_mul (-I)).cpow tendsto_const_nhds hs
  have hlim : pulse W (-1/x) = Complex.sqrt (-I*x) * pulse W x :=
    tendsto_nhds_unique hi ((hroot.mul hr).congr' (eventually_mem_nhdsWithin.mono
      fun t ht => (reflected ha he (hpos ht)).symm))
  have harg : (-I).arg + (x:ℂ).arg ∈ Ioc (-Real.pi) Real.pi := by
    rw [arg_ofReal_of_nonneg hx.le, add_zero]
    exact arg_mem_Ioc _
  have hmul : Complex.sqrt (-I*x) = phase * Complex.sqrt x := mul_cpow harg _
  unfold profile
  push_cast
  rwa [hmul, sqrt_pos_real hx] at hlim

end GridStability
