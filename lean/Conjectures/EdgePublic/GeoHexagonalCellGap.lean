import Mathlib

open Set MeasureTheory Complex
open scoped Real ComplexConjugate ENNReal

-- EDGE-Public, spherical energy and magnetic vortices, V03, DG2.
-- A disjoint family of sectors controls the area cut from the small disk.
-- For equality we use the degree-four positive Fourier polynomial on the circle.
namespace HexCell

noncomputable section

private theorem polar_area {S : Set ℂ} (hm : MeasurableSet S)
    {R a : ℝ} {f : ℝ → ℝ} (ha : a < π)
    (hb : ∀ t ∈ Ioo (-a) a, 0 ≤ f t ∧ f t < R)
    (hS : ∀ r t : ℝ, 0 < r → t ∈ Ioo (-π) π →
      (Complex.polarCoord.symm (r,t) ∈ S ↔ t ∈ Ioo (-a) a ∧ r ∈ Ioo (f t) R)) :
    volume.real S = ∫ t in Ioo (-a) a, (R ^ 2 - f t ^ 2) / 2 := by
  let D := (Ioi (0:ℝ) ×ˢ Ioo (-π) π) ∩ (Complex.polarCoord.symm ⁻¹' S)
  have hp : Measurable (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := by
    simp only [show (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
      fun p => (p.1 : ℂ) * (Real.cos p.2 + (Real.sin p.2 : ℂ) * I) from
        funext Complex.polarCoord_symm_apply]
    fun_prop
  have hD : MeasurableSet D :=
    (measurableSet_Ioi.prod measurableSet_Ioo).inter (hp hm)
  have mem (r t : ℝ) : (r,t) ∈ D ↔ t ∈ Ioo (-a) a ∧ r ∈ Ioo (f t) R := by
    constructor
    · rintro ⟨⟨hr,ht⟩, hz⟩
      exact (hS r t hr ht).mp hz
    · rintro ⟨ht,hr⟩
      have h1 := lt_of_le_of_lt (hb t ht).1 hr.1
      have h2 : t ∈ Ioo (-π) π := ⟨lt_trans (neg_lt_neg ha) ht.1, lt_trans ht.2 ha⟩
      exact ⟨⟨h1,h2⟩,(hS r t h1 h2).mpr ⟨ht,hr⟩⟩
  have hint : Integrable (D.indicator (Prod.fst : ℝ × ℝ → ℝ)) (volume.prod volume) := by
    rw [integrable_indicator_iff hD]
    refine ((continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc :
        IsCompact (Icc (0:ℝ) R ×ˢ Icc (-π) π))).mono_set ?_
    rintro ⟨r,t⟩ h
    exact ⟨⟨h.1.1.le, ((mem r t).mp h).2.2.le⟩, Ioo_subset_Icc_self h.1.2⟩
  rw [← integral_indicator_one hm, ← Complex.integral_comp_polarCoord_symm,
    polarCoord_target]
  have step : (fun p : ℝ × ℝ => p.1 • S.indicator (1 : ℂ → ℝ)
      (Complex.polarCoord.symm p)) =
      (Complex.polarCoord.symm ⁻¹' S).indicator Prod.fst := by
    ext p
    by_cases h : Complex.polarCoord.symm p ∈ S
    · rw [indicator_of_mem (show p ∈ Complex.polarCoord.symm ⁻¹' S from h),
        indicator_of_mem h, Pi.one_apply, smul_eq_mul, mul_one]
    · rw [indicator_of_notMem (show p ∉ Complex.polarCoord.symm ⁻¹' S from h),
        indicator_of_notMem h, smul_zero]
  rw [step, setIntegral_indicator (hp hm)]
  change (∫ x in D, x.1) = _
  rw [← integral_indicator hD, Measure.volume_eq_prod, integral_prod_symm _ hint,
    ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ Ioo (-a) a
  · rw [indicator_of_mem ht]
    have he : (fun r => D.indicator Prod.fst (r,t)) =
        (Ioo (f t) R).indicator (fun r => r) := by
      ext r
      simp only [indicator, mem, ht, true_and]
    rw [he, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (hb t ht).2.le, integral_id]
  · rw [indicator_of_notMem ht]
    simp [indicator, mem, ht]

private theorem cos_arc {a t : ℝ} (ha : 0 < a) (hap : a < π)
    (ht : t ∈ Ioo (-π) π) : Real.cos a < Real.cos t ↔ t ∈ Ioo (-a) a := by
  have h : |t| ≤ π := (abs_lt.mpr ht).le
  rw [← Real.cos_abs t, Real.strictAntiOn_cos.lt_iff_gt ⟨ha.le,hap.le⟩ ⟨abs_nonneg _,h⟩]
  exact abs_lt

private theorem circular_segment {R a : ℝ}
    (ha : 0 < a) (hap : a < π / 2) :
    (∫ t in Ioo (-a) a, (R^2 - (R * Real.cos a / Real.cos t)^2) / 2) =
      R^2 * (a - Real.sin a * Real.cos a) := by
  have hle : -a ≤ a := by linarith
  have hp {t : ℝ} (ht : t ∈ uIcc (-a) a) : 0 < Real.cos t := by
    rw [uIcc_of_le hle] at ht
    exact Real.cos_pos_of_mem_Ioo ⟨lt_of_lt_of_le (neg_lt_neg hap) ht.1, lt_of_le_of_lt ht.2 hap⟩
  let F := fun t => (R^2 * t - (R * Real.cos a)^2 * Real.tan t) / 2
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]
  have hf : IntervalIntegrable (fun t => (R^2 - (R*Real.cos a / Real.cos t)^2) / 2)
      volume (-a) a := by
    apply ContinuousOn.intervalIntegrable
    exact (continuousOn_const.sub
      ((continuousOn_const.div Real.continuous_cos.continuousOn (fun _ h => (hp h).ne')).pow 2)).div_const _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) _ hf]
  · dsimp [F]
    rw [Real.tan_neg,Real.tan_eq_sin_div_cos]
    have hc : Real.cos a ≠ 0 := (hp right_mem_uIcc).ne'
    field_simp
    ring
  · intro t ht
    have ht' := (((hasDerivAt_id' t).const_mul (R^2)).sub
      ((Real.hasDerivAt_tan (hp ht).ne').const_mul ((R*Real.cos a)^2))).div_const 2
    convert ht' using 1
    rw [div_pow]
    ring

private def R : ℝ := √3 / 3

private theorem facts : 0 < R ∧ R < 2 ∧ 3 * R^2 = 1 ∧ 1 < 2*R := by
  unfold R
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h' := Real.sqrt_nonneg 3
  constructor
  · positivity
  refine ⟨?_,?_,?_⟩ <;> nlinarith

private def fan (p : ℂ) := {z : ℂ | ‖z‖ < R ∧ ‖z‖ * ‖p‖^2 < 2*R*(z*conj p).re}
private def cut (p : ℂ) := {z : ℂ | ‖z‖ < R ∧ ‖p‖^2 < 2*(z*conj p).re}

private theorem meas_fan (p : ℂ) : MeasurableSet (fan p) := by
  rw [fan, ofPred_and]
  refine MeasurableSet.inter (measurableSet_lt ?_ ?_) (measurableSet_lt ?_ ?_) <;> fun_prop

private theorem meas_cut (p : ℂ) : MeasurableSet (cut p) := by
  rw [cut, ofPred_and]
  refine MeasurableSet.inter (measurableSet_lt ?_ ?_) (measurableSet_lt ?_ ?_) <;> fun_prop

private theorem turn (u : Circle) (d : ℝ) (z : ℂ) :
    ((u:ℂ)*z * conj ((u:ℂ)*d)).re = z.re*d := by
  rw [map_mul, conj_ofReal, show (u:ℂ)*z * (conj (u:ℂ)*d) =
    ((u:ℂ)*conj (u:ℂ))*(z*d) by ring, mul_conj, ← Complex.sq_norm, Circle.norm_coe]
  simp

private theorem rot_form {p : ℂ} (hp : 0 < ‖p‖) :
    ∃ u : Circle, p = (u:ℂ) * ‖p‖ := by
  refine ⟨⟨p / ‖p‖, ?_⟩, ?_⟩
  · change p / (‖p‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hp, div_self hp.ne']
  · exact (div_mul_cancel₀ p (show (‖p‖ : ℂ) ≠ 0 by exact_mod_cast hp.ne')).symm

private theorem oriented {p : ℂ} (hp : 0 < ‖p‖) :
    volume.real (fan p) = volume.real {z : ℂ | ‖z‖ < R ∧ ‖z‖ * (‖p‖ / (2*R)) < z.re} ∧
    volume.real (cut p) = volume.real {z : ℂ | ‖z‖ < R ∧ ‖p‖ / 2 < z.re} := by
  obtain ⟨u,hu⟩ := rot_form hp
  have hR := facts.1
  have hv (S : Set ℂ) (hm : MeasurableSet S) :
      volume.real S = volume.real ((rotation u) ⁻¹' S) :=
    congrArg ENNReal.toReal ((rotation u).measurePreserving.measure_preimage
      hm.nullMeasurableSet).symm
  rw [hv _ (meas_fan p), hv _ (meas_cut p)]
  constructor
  · congr 1
    ext z
    simp only [fan, mem_preimage, mem_ofPred_eq, rotation_apply, norm_mul, Circle.norm_coe, one_mul]
    rw [show ((u:ℂ)*z * conj p).re = z.re * ‖p‖ by
      exact (congrArg (fun w : ℂ => ((u:ℂ)*z * conj w).re) hu).trans (turn u _ z)]
    apply and_congr_right
    intro _
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity), pow_two,
      show ‖z‖ * (‖p‖ * ‖p‖) = (‖z‖ * ‖p‖)*‖p‖ by ring,
      show 2*R*(z.re*‖p‖) = (z.re*(2*R))*‖p‖ by ring, mul_lt_mul_iff_left₀ hp]
  · congr 1
    ext z
    simp only [cut, mem_preimage, mem_ofPred_eq, rotation_apply, norm_mul, Circle.norm_coe, one_mul]
    rw [show ((u:ℂ)*z * conj p).re = z.re * ‖p‖ by
      exact (congrArg (fun w : ℂ => ((u:ℂ)*z * conj w).re) hu).trans (turn u _ z)]
    rw [pow_two, div_lt_iff₀ (by norm_num : (0:ℝ) < 2),
      show 2*(z.re*‖p‖) = (z.re*2)*‖p‖ by ring, mul_lt_mul_iff_left₀ hp]

private theorem arc_formula {p : ℂ} {a : ℝ} (hp : 0 < ‖p‖) (ha : 0 < a)
    (hu : a ≤ π / 6) (he : ‖p‖ / (2*R) = Real.cos a) :
    volume.real (fan p) = R^2 * a ∧
    volume.real (cut p) = R^2 * (a - Real.sin a * Real.cos a) := by
  have hr := facts.1
  have hap : a < π := by linarith [Real.pi_pos]
  have hac : a < π / 2 := by linarith [Real.pi_pos]
  have hca := Real.cos_pos_of_mem_Ioo (show a ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith,hac⟩)
  have hmid : ‖p‖ / 2 = R * Real.cos a := by rw [← he]; field_simp
  have ht' {t : ℝ} (ht : t ∈ Ioo (-a) a) : Real.cos a < Real.cos t :=
    (cos_arc ha hap ⟨lt_trans (neg_lt_neg hap) ht.1, lt_trans ht.2 hap⟩).mpr ht
  have re (r t : ℝ) : (Complex.polarCoord.symm (r,t)).re = r * Real.cos t := by
    simp [Complex.cos_ofReal_re]
  rw [(oriented hp).1, (oriented hp).2, he, hmid]
  constructor
  · rw [polar_area (R := R) (a := a) (f := fun _ => 0) _ hap
      (fun _ _ => ⟨le_rfl,hr⟩) _]
    · rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith)]
      simp only [smul_eq_mul]
      ring
    · rw [ofPred_and]
      refine MeasurableSet.inter (measurableSet_lt ?_ ?_) (measurableSet_lt ?_ ?_) <;> fun_prop
    · intro r t hr' ht
      rw [mem_ofPred_eq, norm_polarCoord_symm, re, Prod.fst, abs_of_pos hr',
        mul_lt_mul_iff_right₀ hr', cos_arc ha hap ht]
      exact ⟨fun h => ⟨h.2,hr',h.1⟩,fun h => ⟨h.2.2,h.1⟩⟩
  · have hb : ∀ t ∈ Ioo (-a) a, 0 ≤ R * Real.cos a / Real.cos t ∧
        R * Real.cos a / Real.cos t < R := by
      intro t ht
      have hct := hca.trans (ht' ht)
      exact ⟨by positivity,(div_lt_iff₀ hct).mpr (mul_lt_mul_of_pos_left (ht' ht) hr)⟩
    rw [← circular_segment ha hac]
    refine polar_area ?_ hap hb ?_
    · rw [ofPred_and]
      refine MeasurableSet.inter (measurableSet_lt ?_ ?_) (measurableSet_lt ?_ ?_) <;> fun_prop
    · intro r t hr' ht
      rw [mem_ofPred_eq, norm_polarCoord_symm, re, Prod.fst, abs_of_pos hr']
      constructor
      · rintro ⟨hdr,hproj⟩
        have hc : 0 < Real.cos t := pos_of_mul_pos_right
          (lt_trans (mul_pos hr hca) hproj) hr'.le
        have ht1 := (cos_arc ha hap ht).mp ((mul_lt_mul_iff_right₀ hr).mp
          (lt_trans hproj (mul_lt_mul_of_pos_right hdr hc)))
        exact ⟨ht1,(div_lt_iff₀ hc).mpr hproj,hdr⟩
      · rintro ⟨ht1,h0,h1⟩
        exact ⟨h1,(div_lt_iff₀ (hca.trans (ht' ht1))).mp h0⟩

private def frac : ℝ := (√3 / 2) / (π / 3)

private theorem one_sub_pos : 0 < 1 - frac := by
  rw [frac, sub_pos, div_lt_one (by positivity : 0 < π / 3), ← Real.sin_pi_div_three]
  exact Real.sin_lt (by positivity)

private theorem trig_strict {a : ℝ} (ha : 0 < a) (hu : a < π / 6) :
    frac * a < Real.sin a * Real.cos a := by
  have hp : 0 < π/3 := by positivity
  let x := 2*a / (π/3)
  have hx : 0 < x := by unfold x; positivity
  have hy : x < 1 := (div_lt_one hp).mpr (by linarith)
  have h := strictConcaveOn_sin_Icc.2 ⟨le_rfl, Real.pi_pos.le⟩
    ⟨hp.le, by linarith⟩ hp.ne (sub_pos.mpr hy) hx (sub_add_cancel 1 x)
  rw [smul_eq_mul, Real.sin_zero, mul_zero, zero_add, smul_eq_mul, Real.sin_pi_div_three,
    smul_eq_mul, mul_zero, zero_add, smul_eq_mul, show x * (π/3) = 2*a from div_mul_cancel₀ _ hp.ne',
    Real.sin_two_mul] at h
  have e : x * (√3 / 2) = 2 * (frac * a) := by
    unfold frac x
    ring
  linarith

private theorem arc_estimate {p : ℂ} (h1 : 1 ≤ ‖p‖) (h2 : ‖p‖ < 2*R) :
    volume.real (cut p) ≤ (1-frac)*volume.real (fan p) ∧
    (volume.real (cut p) = (1-frac)*volume.real (fan p) →
      ‖p‖ = 1 ∧ volume.real (fan p) = R^2*(π/6)) := by
  have hr := facts.1
  have hpr : 0 < 2*R := by positivity
  have hpp : 0 < ‖p‖ := by linarith
  let a := Real.arccos (‖p‖ / (2*R))
  have ha : 0 < a := Real.arccos_pos.mpr ((div_lt_one hpr).mpr h2)
  have hv : (√3 / 2) * (2*R) = 1 := by
    unfold R
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have hu : a ≤ π/6 := by
    have h : Real.cos (π/6) ≤ ‖p‖ / (2*R) := by
      rw [Real.cos_pi_div_six, le_div_iff₀ hpr, hv]
      exact h1
    have hh := Real.arccos_le_arccos h
    rwa [Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at hh
  have he : ‖p‖ / (2*R) = Real.cos a :=
    (Real.cos_arccos (by linarith [div_pos hpp hpr] : -1 ≤ ‖p‖ / (2*R)) ((div_lt_one hpr).mpr h2).le).symm
  obtain ⟨hf,hc⟩ := arc_formula hpp ha hu he
  rw [hf, hc]
  rcases hu.eq_or_lt with h | h
  · rw [h, Real.sin_pi_div_six, Real.cos_pi_div_six]
    rw [h, Real.cos_pi_div_six, div_eq_iff hpr.ne', hv] at he
    refine ⟨le_of_eq ?_,fun _ => ⟨he,rfl⟩⟩
    unfold frac
    field_simp
    ring
  · have ht : R^2 * (a - Real.sin a * Real.cos a) < (1-frac)*(R^2*a) := by
      linarith [mul_lt_mul_of_pos_left (trig_strict ha h) (pow_pos hr 2)]
    exact ⟨ht.le,fun e => (ht.ne e).elim⟩

private theorem dist_sq (z p : ℂ) :
    ‖z-p‖^2 = ‖z‖^2 + ‖p‖^2 - 2*(z*conj p).re := by
  simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, mul_re, conj_re, conj_im]
  ring

private def separated (S : Finset ℂ) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ ‖x-y‖

private def near (S : Finset ℂ) := S.filter (fun p => 1 ≤ ‖p‖ ∧ ‖p‖ < 2*R)

private theorem disjoint_fans {S : Finset ℂ} (hs : separated S) :
    (↑(near S) : Set ℂ).PairwiseDisjoint fan := by
  intro p hp q hq hne
  obtain ⟨hpS,hp1,_⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqS,hq1,_⟩ := Finset.mem_filter.mp hq
  have hd := hs _ hpS _ hqS hne
  have hbound : 2*R*‖p+q‖ ≤ ‖p‖^2 + ‖q‖^2 := by
    have he := parallelogram_law_with_norm ℝ p q
    nlinarith only [he, facts.2.2.1, sq_nonneg (‖p+q‖ - 3*R),
      one_le_pow₀ hp1 (n := 2), one_le_pow₀ hq1 (n := 2), one_le_pow₀ hd (n := 2)]
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have h := Complex.re_le_norm (z*conj (p+q))
  rw [norm_mul, norm_conj, map_add, mul_add, add_re] at h
  have hr := facts.1
  linarith only [hz.2, hz'.2, mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*R),
    mul_le_mul_of_nonneg_left hbound (norm_nonneg z)]

private def cell (S : Finset ℂ) := {z : ℂ | ‖z‖ ≤ 2 ∧ ∀ p ∈ S, ‖z‖ ≤ ‖z-p‖}

private theorem covered {S : Finset ℂ} (h0 : 0 ∈ S) (hs : separated S) :
    Metric.ball (0:ℂ) R ⊆ cell S ∪ ⋃ p ∈ near S, cut p := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  by_cases h : ∀ p ∈ S, ‖z‖ ≤ ‖z-p‖
  · exact Or.inl ⟨(hz.trans facts.2.1).le,h⟩
  push Not at h
  obtain ⟨p,hp,hlt⟩ := h
  have hn : p ≠ 0 := by rintro rfl; simp at hlt
  have h1 : 1 ≤ ‖p‖ := by simpa using hs _ hp _ h0 hn
  have h2 : ‖p‖ < 2*R := by
    have hh := norm_sub_le z (z-p)
    rw [sub_sub_cancel] at hh
    linarith
  refine Or.inr (mem_iUnion₂.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,h1,h2⟩,hz,?_⟩)
  have ht := pow_lt_pow_left₀ hlt (norm_nonneg _) (show (2:ℕ) ≠ 0 by decide)
  linarith only [ht, dist_sq z p]

private theorem cell_integral (S : Finset ℂ) :
    (∫ x in (-2:ℝ)..2, ∫ y in (-2:ℝ)..2,
      let z := (x:ℂ)+I*(y:ℂ)
      if ‖z‖ ≤ 2 ∧ ∀ p ∈ S, ‖z‖ ≤ ‖z-p‖ then (1:ℝ) else 0) = volume.real (cell S) := by
  classical
  let B := Icc (-2:ℝ) 2
  let A := measurableEquivRealProd.symm ⁻¹' cell S
  have hm : MeasurableSet (cell S) := by
    apply IsClosed.measurableSet
    simp only [cell, ofPred_and, ofPred_forall]
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_iInter fun p => isClosed_iInter fun _ =>
        isClosed_le continuous_norm (by fun_prop))
  have hA : MeasurableSet A := measurableEquivRealProd.symm.measurable hm
  have sub : A ⊆ B ×ˢ B := by
    rintro ⟨x,y⟩ h
    have hn : ‖measurableEquivRealProd.symm (x,y)‖ ≤ 2 := h.1
    exact ⟨abs_le.mp ((abs_re_le_norm _).trans hn),abs_le.mp ((abs_im_le_norm _).trans hn)⟩
  have hint : IntegrableOn (A.indicator (fun _ => (1:ℝ))) (B ×ˢ B) (volume.prod volume) := by
    apply IntegrableOn.indicator _ hA
    exact integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have hv : volume.real (cell S) = (volume.prod volume).real A := by
    rw [← Measure.volume_eq_prod]
    exact congrArg ENNReal.toReal (volume_preserving_equiv_real_prod.symm.measure_preimage
      hm.nullMeasurableSet).symm
  have hl : (-2:ℝ) ≤ 2 := by norm_num
  rw [hv, ← integral_indicator_one hA]
  have he : (∫ z in B ×ˢ B, A.indicator (fun _ => (1:ℝ)) z ∂volume.prod volume) =
      ∫ z, A.indicator (1 : ℝ × ℝ → ℝ) z ∂volume.prod volume := by
    rw [setIntegral_indicator hA, inter_eq_right.mpr sub, integral_indicator hA]
    rfl
  rw [← he, setIntegral_prod _ hint]
  simp_rw [intervalIntegral.integral_of_le hl, ← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  have hxy : measurableEquivRealProd.symm (x,y) = (x:ℂ) + I*(y:ℂ) := by
    apply Complex.ext <;> simp [measurableEquivRealProd_symm_apply]
  rw [← hxy]
  split
  · rename_i h
    rw [indicator_of_mem (show (x,y) ∈ A from h)]
  · rename_i h
    rw [indicator_of_notMem (show (x,y) ∉ A from h)]

private theorem area_bound {S : Finset ℂ} (h0 : 0 ∈ S) (hs : separated S) :
    √3/2 ≤ volume.real (cell S) ∧ (volume.real (cell S) = √3/2 →
      (near S).card = 6 ∧ ∀ p ∈ near S, ‖p‖ = 1) := by
  let B := Metric.ball (0:ℂ) R
  have hB : volume B ≠ ∞ := measure_ball_lt_top.ne
  have hv : volume.real B = R^2 * π := by
    rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal facts.1.le, ENNReal.coe_toReal]
    rfl
  have hsat : (1-frac) * volume.real B = volume.real B - √3/2 := by
    rw [hv, sub_mul, one_mul, sub_right_inj]
    unfold frac
    have e := facts.2.2.1
    field_simp
    nlinarith [congrArg (fun t : ℝ => √3 * t) e]
  have hsub (p : ℂ) : fan p ⊆ B := fun _ hz => mem_ball_zero_iff.mpr hz.1
  have hpack : ∑ p ∈ near S, volume.real (fan p) ≤ volume.real B := by
    rw [← measureReal_biUnion_finset (disjoint_fans hs) (fun p _ => meas_fan p)
      (fun p _ => measure_ne_top_of_subset (hsub p) hB)]
    exact measureReal_mono (iUnion₂_subset fun p _ => hsub p) hB
  have hf : volume (cell S ∪ ⋃ p ∈ near S, cut p) ≠ ∞ := by
    refine measure_ne_top_of_subset (s := Metric.closedBall (0:ℂ) 2) ?_
      measure_closedBall_lt_top.ne
    intro z hz
    rw [mem_closedBall_zero_iff]
    rcases hz with h | h
    · exact h.1
    · obtain ⟨p,_,hz'⟩ := mem_iUnion₂.mp h
      exact (hz'.1.trans facts.2.1).le
  have hcov : volume.real B ≤ volume.real (cell S) + ∑ p ∈ near S, volume.real (cut p) := by
    exact (measureReal_mono (covered h0 hs) hf).trans ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (measureReal_biUnion_finset_le _ _)))
  have hest (p : ℂ) (hp : p ∈ near S) :
      volume.real (cut p) ≤ (1-frac)*volume.real (fan p) :=
    (arc_estimate (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2).1
  have htot := Finset.sum_le_sum hest
  rw [← Finset.mul_sum] at htot
  have hl := mul_le_mul_of_nonneg_left hpack one_sub_pos.le
  refine ⟨by linarith only [hcov,htot,hl,hsat],?_⟩
  intro heq
  have hfull := (mul_left_cancel₀ one_sub_pos.ne'
    (show (1-frac)*(∑ p ∈ near S, volume.real (fan p)) = (1-frac)*volume.real B
      by linarith only [hcov,htot,hl,hsat,heq]))
  have hsum : (∑ p ∈ near S, volume.real (cut p)) =
      ∑ p ∈ near S, (1-frac)*volume.real (fan p) := by
    rw [← Finset.mul_sum]
    linarith only [hcov,htot,hl,hsat,heq]
  have hh := (Finset.sum_eq_sum_iff_of_le hest).mp hsum
  have hunit (p : ℂ) (hp : p ∈ near S) :=
    (arc_estimate (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2).2 (hh p hp)
  refine ⟨?_,fun p hp => (hunit p hp).1⟩
  rw [Finset.sum_congr rfl (fun p hp => (hunit p hp).2), Finset.sum_const, nsmul_eq_mul,
    hv] at hfull
  have hr := facts.1
  have hd : 0 < R^2*(π/6) := by positivity
  have hcard : ((near S).card : ℝ) = 6 := mul_right_cancel₀ hd.ne'
    (hfull.trans (by ring))
  exact_mod_cast hcard

-- The kernel is nonpositive at all admissible off-diagonal inner products.
private def kernel (z : ℂ) : ℝ :=
  3 + 6*z.re + 5*(z^2).re + 3*(z^3).re + (z^4).re

private theorem factor_kernel {z : ℂ} (hz : ‖z‖ = 1) :
    kernel z = (z.re+1)*(2*z.re+1)^2*(2*z.re-1) := by
  have hs : z.re^2 + z.im^2 = 1 := by linarith [Complex.sq_norm_sub_sq_re z, congrArg (·^2) hz]
  calc
    kernel z = (z.re+1)*(2*z.re+1)^2*(2*z.re-1) +
        (z.re^2 + z.im^2 - 1)*(z.im^2 - 7*z.re^2 - 9*z.re - 4) := by
      unfold kernel
      simp only [show z^4 = z^3*z from pow_succ _ 3, show z^3 = z^2*z from pow_succ _ 2,
        pow_two, mul_re, mul_im]
      ring
    _ = _ := by rw [hs]; ring

private theorem moment_nonneg (T : Finset ℂ) (n : ℕ) :
    0 ≤ ∑ z ∈ T, ∑ w ∈ T, ((z*conj w)^n).re := by
  let b := ∑ z ∈ T, z^n
  have h := sq_nonneg ‖b‖
  have eq : normSq (∑ z ∈ T, z^n) = ∑ z ∈ T, ∑ w ∈ T, ((z*conj w)^n).re := by
    rw [show normSq (∑ z ∈ T, z^n) = (b*conj b).re by rw [mul_conj, ofReal_re]]
    unfold b
    simp only [map_sum, map_pow, Finset.sum_mul, Finset.mul_sum, Complex.re_sum, mul_pow]
    rw [Finset.sum_comm]
  rw [← eq, ← Complex.sq_norm]
  exact h

private theorem exact_angles (T : Finset ℂ) (ht : T.card = 6)
    (hu : ∀ z ∈ T, ‖z‖ = 1) (hs : separated T) :
    ∀ z ∈ T, ∀ w ∈ T, z ≠ w → kernel (z*conj w) = 0 := by
  classical
  have hpt (z : ℂ) (hz : z ∈ T) (w : ℂ) (hw : w ∈ T) :
      kernel (z*conj w) ≤ if z = w then 18 else 0 := by
    have h1 : ‖z*conj w‖ = 1 := by rw [norm_mul,norm_conj,hu z hz,hu w hw,one_mul]
    rw [factor_kernel h1]
    split
    · rename_i h
      subst w
      rw [mul_conj, ← Complex.sq_norm, hu z hz]
      norm_num
    · rename_i h
      have hd := dist_sq z w
      rw [hu z hz, hu w hw] at hd
      have hr : 2*(z*conj w).re - 1 ≤ 0 := by
        linarith [one_le_pow₀ (hs z hz w hw h) (n:=2)]
      have hl : 0 ≤ (z*conj w).re + 1 := by
        linarith [(abs_le.mp (abs_re_le_norm (z*conj w))).1]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hl (sq_nonneg _)) hr
  have hrow (z : ℂ) (hz : z ∈ T) :
      (∑ w ∈ T, kernel (z*conj w)) ≤ ∑ w ∈ T, if z = w then 18 else 0 :=
    Finset.sum_le_sum (hpt z hz)
  have hsum := Finset.sum_le_sum hrow
  have hl : 108 ≤ ∑ z ∈ T, ∑ w ∈ T, kernel (z*conj w) := by
    have h := moment_nonneg T 1
    simp only [pow_one] at h
    simp only [kernel, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, ht, Nat.cast_ofNat]
    linarith only [h, moment_nonneg T 2, moment_nonneg T 3, moment_nonneg T 4]
  have htop : (∑ z ∈ T, ∑ w ∈ T, if z = w then (18:ℝ) else 0) = 108 := by
    calc
      _ = ∑ _ ∈ T, (18:ℝ) := Finset.sum_congr rfl (fun z hz => by simp [hz])
      _ = _ := by norm_num [ht]
  have hall := (Finset.sum_eq_sum_iff_of_le hrow).mp (hsum.antisymm (htop.le.trans hl))
  intro z hz w hw hne
  have hh := (Finset.sum_eq_sum_iff_of_le (hpt z hz)).mp (hall z hz) w hw
  simpa [hne] using hh

private def ω : ℂ := (1:ℂ)/2 + I*((√3/2 : ℝ):ℂ)

private theorem coords : ω.re = 1/2 ∧ ω.im = √3/2 := by
  simp [ω]

private theorem powers :
    ω^2 = ω-1 ∧ ω^3 = -1 ∧ ω^4 = -ω ∧ ω^5 = 1-ω := by
  have h2 : ω^2 = ω-1 := by
    apply Complex.ext
    · rw [pow_two, mul_re, sub_re, one_re, coords.1,coords.2]
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    · rw [pow_two, mul_im, sub_im, one_im, coords.1,coords.2]
      ring
  have h3 : ω^3 = -1 := by
    rw [show ω^3 = ω^2*ω from pow_succ _ 2,h2, sub_mul, ← pow_two,h2]
    ring
  have h4 : ω^4 = -ω := by rw [show ω^4 = ω^3*ω from pow_succ _ 3,h3,neg_one_mul]
  exact ⟨h2,h3,h4,by rw [show ω^5 = ω^4*ω from pow_succ _ 4,h4,neg_mul, ← pow_two,h2]; ring⟩

private theorem kernel_roots {z : ℂ} (hn : ‖z‖ = 1) (hk : kernel z = 0) :
    ∃ j : Fin 6, z = ω^j.val := by
  have hs : z.re^2 + z.im^2 = 1 := by linarith [Complex.sq_norm_sub_sq_re z, congrArg (·^2) hn]
  have hy (hx : z.re^2 = 1/4) : z.im = √3/2 ∨ z.im = -(√3/2) :=
    eq_or_eq_neg_of_sq_eq_sq _ _ (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)])
  rw [factor_kernel hn] at hk
  rcases mul_eq_zero.mp hk with h | h
  · rcases mul_eq_zero.mp h with h | h
    · have h1 : z.re = -1 := by linarith
      have h2 : z.im = 0 := by rw [h1] at hs; nlinarith
      refine ⟨3,?_⟩
      change z = ω^3
      rw [powers.2.1]
      exact Complex.ext (by simpa using h1) (by simpa using h2)
    · have h1 : z.re = -(1/2) := by linarith [sq_eq_zero_iff.mp h]
      rcases hy (by rw [h1]; norm_num) with h2 | h2
      · refine ⟨2,?_⟩
        change z = ω^2
        rw [powers.1]
        apply Complex.ext <;> simp [coords.1,coords.2,h1,h2]
        ring
      · refine ⟨4,?_⟩
        change z = ω^4
        rw [powers.2.2.1]
        apply Complex.ext <;> simp [coords.1,coords.2,h1,h2]
  · have h1 : z.re = 1/2 := by linarith
    rcases hy (by rw [h1]; norm_num) with h2 | h2
    · refine ⟨1,?_⟩
      change z = ω^1
      rw [pow_one]
      exact Complex.ext (h1.trans coords.1.symm) (h2.trans coords.2.symm)
    · refine ⟨5,?_⟩
      change z = ω^5
      rw [powers.2.2.2]
      apply Complex.ext <;> simp [coords.1,coords.2,h1,h2]
      ring

private theorem grid (T : Finset ℂ) (ht : T.card = 6)
    (hu : ∀ z ∈ T, ‖z‖ = 1) (hs : separated T) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z : ℂ, (z ∈ T ↔ ∃ j : Fin 6, z = c*ω^j.val) := by
  classical
  obtain ⟨c,hc⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  let F := fun j : Fin 6 => c*ω^j.val
  have hsub : T ⊆ Finset.univ.image F := by
    intro z hz
    apply Finset.mem_image.mpr
    by_cases he : z = c
    · refine ⟨0,Finset.mem_univ _,?_⟩
      simp [F,he]
    have hn : ‖z*conj c‖ = 1 := by rw [norm_mul, norm_conj, hu z hz, hu c hc, one_mul]
    obtain ⟨j,hj⟩ := kernel_roots hn (exact_angles T ht hu hs z hz c hc he)
    refine ⟨j,Finset.mem_univ _,?_⟩
    dsimp [F]
    rw [← hj, mul_left_comm, mul_conj, ← Complex.sq_norm, hu c hc]
    simp
  have heq := Finset.eq_of_subset_of_card_le hsub (Finset.card_image_le.trans
    (by simp [ht]))
  refine ⟨c,hu c hc,fun z => ?_⟩
  rw [heq]
  simp [F, eq_comm]

private theorem no_extra {z : ℂ} (hn : 0 < ‖z‖) (hh : ‖z‖ ≤ 5/4)
    (h : ∀ j : Fin 6, 2*(z*conj (ω^j.val)).re ≤ ‖z‖^2) : False := by
  have h0 : 2*(z*conj (ω^0)).re ≤ ‖z‖^2 := h 0
  have h1 : 2*(z*conj (ω^1)).re ≤ ‖z‖^2 := h 1
  have h2 : 2*(z*conj (ω^2)).re ≤ ‖z‖^2 := h 2
  have h3 : 2*(z*conj (ω^3)).re ≤ ‖z‖^2 := h 3
  have h4 : 2*(z*conj (ω^4)).re ≤ ‖z‖^2 := h 4
  have h5 : 2*(z*conj (ω^5)).re ≤ ‖z‖^2 := h 5
  simp only [powers.1,powers.2.1,powers.2.2.1,powers.2.2.2,pow_zero,pow_one,
    mul_re, conj_re, conj_im, neg_re, neg_im, sub_re, sub_im, one_re, one_im,
    coords.1,coords.2] at h0 h1 h2 h3 h4 h5
  have hx : |2*z.re| ≤ ‖z‖^2 := abs_le.mpr ⟨by linarith only [h3], by linarith only [h0]⟩
  have hy : |√3*z.im| ≤ ‖z‖^2 :=
    abs_le.mpr ⟨by linarith only [h4,h5], by linarith only [h1,h2]⟩
  have hx' := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hy' := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs, mul_pow] at hx'
  rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at hy'
  have hr : ‖z‖^2 ≤ (5/4:ℝ)^2 := pow_le_pow_left₀ hn.le hh 2
  linarith only [hx',hy', Complex.sq_norm_sub_sq_re z, pow_pos hn 2,
    mul_le_mul_of_nonneg_left hr (sq_nonneg ‖z‖)]

private theorem equality_case {S : Finset ℂ} (hs : separated S)
    (ht : (near S).card = 6) (hu : ∀ z ∈ near S, ‖z‖ = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z : ℂ,
      ((z ∈ S ∧ z ≠ 0 ∧ ‖z‖ ≤ 5/4) ↔ ∃ j : Fin 6, z = c*ω^j.val) := by
  have hsub : near S ⊆ S := Finset.filter_subset _ _
  obtain ⟨c,hc,hgrid⟩ := grid (near S) ht hu
    (fun p hp q hq => hs p (hsub hp) q (hsub hq))
  refine ⟨c,hc,fun z => ?_⟩
  rw [← hgrid z]
  constructor
  · rintro ⟨hz,hne,hle⟩
    by_contra ho
    have hn : ‖z * conj c‖ = ‖z‖ := by rw [norm_mul, norm_conj, hc, mul_one]
    apply no_extra (z := z*conj c) (by rw [hn]; exact norm_pos_iff.mpr hne) (hn.le.trans hle)
    intro j
    have hm := (hgrid (c*ω^j.val)).mpr ⟨j,rfl⟩
    have hd := hs z hz _ (hsub hm) (fun e => ho (e.symm ▸ hm))
    have he := dist_sq z (c*ω^j.val)
    rw [hu _ hm, map_mul, ← mul_assoc] at he
    rw [hn]
    linarith only [he,one_le_pow₀ hd (n:=2)]
  · intro hz
    have hn := hu _ hz
    exact ⟨hsub hz,norm_pos_iff.mp (by rw [hn]; norm_num),by rw [hn]; norm_num⟩

end
end HexCell

open HexCell

theorem Conjectures.EdgePublic.GeoHexagonalCellGap : (by
  classical
  exact (let K := fun a : ℝ => ∫ t in Set.Ioi (0:ℝ), Real.exp (-a*Real.cosh t)
let b := Real.sqrt 3/2
let ω := (1:ℂ)/2+Complex.I*(b:ℂ)
let L := fun z : ℤ × ℤ => (z.1:ℂ)+(z.2:ℂ)*ω

∀ S : Finset ℂ, 0 ∈ S → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ ‖x-y‖) →
let area := ∫ x in (-2:ℝ)..2, ∫ y in (-2:ℝ)..2,
 let z := (x:ℂ)+Complex.I*(y:ℂ)
 if ‖z‖ ≤ 2 ∧ ∀ p ∈ S, ‖z‖ ≤ ‖z-p‖ then (1:ℝ) else 0
b ≤ area ∧ (area = b → ∃ c : ℂ, ‖c‖ = 1 ∧
 ∀ z : ℂ, ((z ∈ S ∧ z ≠ 0 ∧ ‖z‖ ≤ 5/4) ↔ ∃ j : Fin 6, z = c*ω^j.val)))) := by
  classical
  intro K b rot L S h0 hs area
  have he : area = volume.real (cell S) := cell_integral S
  obtain ⟨hle,heq⟩ := area_bound h0 hs
  rw [he]
  refine ⟨hle,fun h => ?_⟩
  exact equality_case hs (heq h).1 (heq h).2
