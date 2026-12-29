import Mathlib

open MeasureTheory Metric Set Real
open scoped RealInnerProductSpace Pointwise Classical

noncomputable section
namespace Super

variable {d N : ℕ}

-- Integrating a cone in two ways identifies the chordal cap measure.
def weight (d : ℕ) (t : ℝ) := t^(d-1)*(1-t^2/4)^(((d:ℝ)-2)/2)
def area (d : ℕ) (r : ℝ) := ∫ t in (0:ℝ)..r, weight d t

lemma wc (hd : 2 ≤ d) : Continuous (weight d) := by
  have h : 0 ≤ ((d:ℝ)-2)/2 := by
    have : (2:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  exact (continuous_id.pow _).mul ((show Continuous (fun t : ℝ => 1-t^2/4) by
    fun_prop).rpow_const fun _ => Or.inr h)

lemma ang (hd : 2 ≤ d) {u : ℝ} (hu : u ∈ Icc 0 π) :
    area d (2*sin (u/2)) = ∫ t in (0:ℝ)..u, sin t ^ (d-1) := by
  have h := intervalIntegral.integral_comp_mul_deriv
    (a := 0) (b := u) (f := fun t => 2*sin (t/2)) (f' := fun t => cos (t/2))
    (fun t _ => by
      convert (((hasDerivAt_id' t).div_const 2).sin.const_mul 2) using 1
      ring) (by fun_prop) (wc hd)
  simp only [zero_div, sin_zero, mul_zero, Function.comp_apply] at h
  unfold area
  rw [← h]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hu.1] at ht
  have hc := cos_nonneg_of_mem_Icc (x := t/2)
    ⟨by linarith [ht.1, pi_pos], by linarith [ht.2, hu.2]⟩
  have he : 1-(2*sin (t/2))^2/4 = cos (t/2)^2 := by
    nlinarith [sin_sq_add_cos_sq (t/2)]
  change weight d (2*sin (t/2))*cos (t/2) = sin t^(d-1)
  rw [weight, he, ← Real.rpow_natCast_mul hc, show
    (↑(2:ℕ) : ℝ) * (((d:ℝ)-2)/2) = ↑(d-2 : ℕ) by rw [Nat.cast_sub hd]; norm_num; ring,
    Real.rpow_natCast, mul_assoc, ← pow_succ, show d-2+1 = d-1 by omega,
    ← mul_pow, ← sin_two_mul, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

abbrev Vect (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Space (d : ℕ) := WithLp 2 (ℝ × Vect d)
abbrev Surf (d : ℕ) := sphere (0 : Space d) 1

def sector (c : ℝ) := {p : ℝ × ℝ | Real.sqrt (p.1^2+p.2^2) < 1 ∧
    c * Real.sqrt (p.1^2+p.2^2) < p.1}

def axisCone (d : ℕ) (c : ℝ) := {p : ℝ × Vect d | (p.1, ‖p.2‖) ∈ sector c}

lemma sector_ms (c : ℝ) : MeasurableSet (sector c) := by
  let h := fun p : ℝ × ℝ => Real.sqrt (p.1^2+p.2^2)
  have hm : Measurable h := by unfold h; fun_prop
  exact (measurableSet_lt hm (measurable_const (a := (1:ℝ)))).inter
    (measurableSet_lt ((measurable_const (a := c)).mul hm) measurable_fst)

lemma axis_ms (d : ℕ) (c : ℝ) : MeasurableSet (axisCone d c) :=
  (sector_ms c).preimage (show Measurable (fun p : ℝ × Vect d => (p.1, ‖p.2‖)) by fun_prop)

lemma axis_bd (d : ℕ) (c : ℝ) : axisCone d c ⊆ ball 0 1 := by
  intro p hp
  have h : Real.sqrt (p.1^2 + ‖p.2‖^2) < 1 := hp.1
  have h' : p.1^2 + ‖p.2‖^2 < 1 := by
    simpa using (Real.sqrt_lt (by positivity) zero_le_one).mp h
  rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, abs_lt]
  constructor
  · constructor <;> nlinarith [sq_nonneg ‖p.2‖]
  · nlinarith [sq_nonneg p.1]

def planar (d : ℕ) (c : ℝ) (p : ℝ × ℝ) :=
  if p.2 > 0 ∧ p ∈ sector c then p.2^(d-1) else (0:ℝ)

lemma planar_int (d : ℕ) (c : ℝ) : Integrable (planar d c) := by
  let S := {p : ℝ × ℝ | p.2 > 0} ∩ sector c
  have hs : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter (sector_ms c)
  have hsub : S ⊆ closedBall 0 1 := by
    intro p hp
    have h : Real.sqrt (p.1^2 + p.2^2) < 1 := hp.2.1
    have h' : p.1^2 + p.2^2 < 1 := by
      simpa using (Real.sqrt_lt (by positivity) zero_le_one).mp h
    rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_le, abs_le]
    constructor <;> constructor <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  have hc : Continuous (fun p : ℝ × ℝ => p.2^(d-1)) := by fun_prop
  have h := (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℝ × ℝ) 1)
    (μ := volume)).mono_set hsub
  refine ((integrable_indicator_iff hs).2 h).congr ?_
  filter_upwards with p
  simp [planar,S,indicator]

set_option maxHeartbeats 800000 in
lemma axis_volume (hd : 2 ≤ d) (c : ℝ) :
    volume.real (axisCone d c) =
    (d:ℝ) * volume.real (ball (0 : Vect d) 1) * ∫ p, planar d c p := by
  have _hne : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  let f := (axisCone d c).indicator (fun _ => (1:ℝ))
  have hf : Integrable f := (integrable_indicator_iff (axis_ms d c)).2
    (integrableOn_const (measure_mono (axis_bd d c) |>.trans_lt measure_ball_lt_top).ne)
  rw [← integral_indicator_one (μ := volume) (axis_ms d c)]
  change (∫ p, f p ∂volume.prod volume) =
    (d:ℝ)*volume.real (ball (0 : Vect d) 1)*(∫ p, planar d c p ∂volume.prod volume)
  rw [integral_prod f hf, integral_prod (planar d c) (planar_int d c), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  let g := fun t : ℝ => (sector c).indicator (fun _ => (1:ℝ)) (x,t)
  change (∫ v : Vect d, g ‖v‖) = _
  have hg : (∫ t in Ioi (0:ℝ), t^(d-1) • g t) = ∫ t, planar d c (x,t) := by
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with t
    simp only [Set.indicator, g, planar, mem_Ioi, gt_iff_lt, smul_eq_mul]
    by_cases ht : 0 < t
    · simp only [ht, true_and, ↓reduceIte, mul_ite, mul_one, mul_zero]
    · simp only [ht, false_and, ↓reduceIte]
  rw [integral_fun_norm_addHaar volume g, finrank_euclideanSpace, Fintype.card_fin, hg,
    nsmul_eq_mul, smul_eq_mul, mul_assoc]

set_option maxHeartbeats 800000 in
lemma planar_volume (d : ℕ) {u : ℝ} (hu : u ∈ Icc 0 π) :
    (∫ p, planar d (cos u) p) = (∫ r in Ioo (0:ℝ) 1, r*r^(d-1)) *
      ∫ t in (0:ℝ)..u, sin t^(d-1) := by
  rw [← integral_comp_polarCoord_symm, intervalIntegral.integral_of_le hu.1,
    integral_Ioc_eq_integral_Ioo, ← setIntegral_prod_mul]
  let S := Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) u
  have hs : S ⊆ polarCoord.target := fun p hp =>
    ⟨hp.1.1, by exact ⟨by linarith [hp.2.1, pi_pos], hp.2.2.trans_le hu.2⟩⟩
  let g := fun p : ℝ × ℝ => p.1 * p.1^(d-1) * sin p.2^(d-1)
  have hS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  change _ = ∫ p in S, g p
  have he : (∫ p in polarCoord.target, S.indicator g p) = ∫ p in S, g p := by
    rw [setIntegral_indicator hS, inter_eq_self_of_subset_right hs]
  rw [← he]
  apply setIntegral_congr_fun polarCoord.open_target.measurableSet
  rintro ⟨r,t⟩ ⟨hr, ht⟩
  change 0 < r at hr
  change t ∈ Ioo (-π) π at ht
  have hsq : Real.sqrt ((r*cos t)^2+(r*sin t)^2) = r := by
    rw [show (r*cos t)^2+(r*sin t)^2 = r^2 by
      nlinarith [congrArg (fun x : ℝ => r^2*x) (cos_sq_add_sin_sq t)], Real.sqrt_sq hr.le]
  have hiff : (r * sin t > 0 ∧ (r*cos t,r*sin t) ∈ sector (cos u)) ↔
      (r,t) ∈ S := by
    change (0 < r * sin t ∧ Real.sqrt ((r*cos t)^2+(r*sin t)^2) < 1 ∧
      cos u * Real.sqrt ((r*cos t)^2+(r*sin t)^2) < r*cos t) ↔
      (0 < r ∧ r < 1) ∧ (0 < t ∧ t < u)
    rw [hsq, mul_pos_iff_of_pos_left hr, mul_comm (cos u) r, mul_lt_mul_iff_right₀ hr]
    constructor
    · rintro ⟨h, h1, h2⟩
      have h0 : 0 < t := by
        by_contra! hn
        linarith [sin_nonpos_of_nonpos_of_neg_pi_le hn ht.1.le]
      exact ⟨⟨hr,h1⟩,h0,lt_of_not_ge fun hu' =>
        h2.not_ge (strictAntiOn_cos.antitoneOn hu ⟨h0.le,ht.2.le⟩ hu')⟩
    · rintro ⟨⟨_,h1⟩,h0,h2⟩
      exact ⟨sin_pos_of_pos_of_lt_pi h0 ht.2,h1,cos_lt_cos_of_nonneg_of_le_pi h0.le hu.2 h2⟩
  change r * planar d (cos u) (r*cos t,r*sin t) = S.indicator g (r,t)
  unfold planar
  split
  · next h =>
      rw [indicator_of_mem (hiff.mp h)]
      change r*(r*sin t)^(d-1) = r*r^(d-1)*sin t^(d-1)
      rw [mul_pow,mul_assoc]
  · next h => rw [indicator_of_notMem (mt hiff.mpr h),mul_zero]


abbrev surf (d : ℕ) : Measure (Surf d) := (volume : Measure (Space d)).toSphere



def axis (d : ℕ) : Space d := WithLp.toLp 2 (1,0)

lemma axis_unit (d : ℕ) : ‖axis d‖ = 1 := by
  simp [axis]

lemma diameter (x y : Surf d) : dist x y ≤ 2 := by
  rw [Subtype.dist_eq, dist_eq_norm]
  have h := norm_sub_le x.val y.val
  rw [norm_eq_of_mem_sphere,norm_eq_of_mem_sphere] at h
  exact h.trans (by norm_num)

def cone (z : Surf d) (c : ℝ) := {p : Space d | ‖p‖ < 1 ∧ c * ‖p‖ < ⟪p, z.val⟫}

lemma cone_ms (z : Surf d) (c : ℝ) : MeasurableSet (cone z c) := by
  have h : Measurable (fun v : Space d => ⟪v,z.val⟫) := by fun_prop
  exact (measurableSet_lt measurable_norm (measurable_const (a := (1:ℝ)))).inter
    (measurableSet_lt ((measurable_const (a := c)).mul measurable_norm) h)

lemma cone_eq (z : Surf d) {r : ℝ} (hr : 0 ≤ r) :
    Ioo (0:ℝ) 1 • (Subtype.val '' ball z r) = cone z (1-r^2/2) := by
  have h (y : Surf d) : y ∈ ball z r ↔ 1-r^2/2 < ⟪y.val,z.val⟫ := by
    rw [mem_ball, ← sq_lt_sq₀ dist_nonneg hr, Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real,
      norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]
    constructor <;> intro h1 <;> linarith
  ext p
  constructor
  · rintro ⟨a, ha, _, ⟨y, hy, rfl⟩, rfl⟩
    simp only [cone, mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos ha.1,
      norm_eq_of_mem_sphere, mul_one, real_inner_smul_left]
    exact ⟨ha.2, by rw [mul_comm _ a]; exact mul_lt_mul_of_pos_left ((h y).mp hy) ha.1⟩
  · rintro ⟨hp, hx⟩
    have hn : 0 < ‖p‖ := norm_pos_iff.mpr fun he => by simp [he] at hx
    let y : Surf d := ⟨‖p‖⁻¹ • p, by
      rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        inv_mul_cancel₀ hn.ne']⟩
    refine ⟨‖p‖, ⟨hn,hp⟩, y.val, ⟨y, (h y).mpr ?_, rfl⟩, smul_inv_smul₀ hn.ne' p⟩
    change _ < ⟪‖p‖⁻¹ • p,z.val⟫
    rw [real_inner_smul_left, ← div_eq_inv_mul, lt_div_iff₀ hn]
    exact hx

set_option maxHeartbeats 800000 in
lemma cone_rotate (z : Surf d) (c : ℝ) :
    volume.real (cone z c) = volume.real (axisCone d c) := by
  let e := (ℝ ∙ (axis d - z.val))ᗮ.reflection
  have he : e (axis d) = z.val := Submodule.reflection_sub ((axis_unit d).trans
    (norm_eq_of_mem_sphere z).symm)
  have hp := e.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ (Vect d))
  rw [← hp.measureReal_preimage (cone_ms z c).nullMeasurableSet]
  congr 1
  ext p
  change (‖e (WithLp.toLp 2 p)‖ < 1 ∧ c * ‖e (WithLp.toLp 2 p)‖ <
    ⟪e (WithLp.toLp 2 p), z.val⟫) ↔ _
  rw [e.norm_map, ← he, e.inner_map_map]
  simp [WithLp.prod_norm_eq_of_L2, axis, axisCone, sector, Real.norm_eq_abs]

def factor (d : ℕ) : ℝ :=
  (Module.finrank ℝ (Space d) : ℝ) * ((d:ℝ) * volume.real (ball (0 : Vect d) 1) *
    (∫ r in Ioo (0:ℝ) 1, r*r^(d-1)))

lemma cap (hd : 2 ≤ d) (z : Surf d) {r : ℝ} (hr : r ∈ Icc 0 2) :
    (surf d).real (ball z r) = factor d * area d r := by
  let u := 2 * arcsin (r/2)
  have hu : u ∈ Icc 0 π := by
    have hp : 0 ≤ arcsin (r/2) := arcsin_nonneg.mpr (by linarith [hr.1])
    unfold u
    exact ⟨by linarith, by linarith [arcsin_le_pi_div_two (r/2)]⟩
  have ht : sin (arcsin (r/2)) = r/2 := sin_arcsin (by linarith [hr.1]) (by linarith [hr.2])
  have h1 : cos u = 1-r^2/2 := by unfold u; rw [cos_two_mul_eq_one_sub, ht]; ring
  have h2 : 2*sin (u/2) = r := by unfold u; rw [mul_div_cancel_left₀ _ two_ne_zero, ht]; ring
  have ha := ang hd hu
  rw [h2] at ha
  rw [surf, measureReal_def, Measure.toSphere_apply' _ measurableSet_ball,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, cone_eq z hr.1, ← h1,
    ← measureReal_def, cone_rotate, axis_volume hd, planar_volume d hu, ha]
  unfold factor
  ring

lemma weight_bounds (hd : 2 ≤ d) {t : ℝ} (ht : t ∈ Icc 0 2) :
    0 ≤ weight d t ∧ weight d t ≤ t^(d-1) := by
  have ht0 := ht.1
  have hv : 0 ≤ 1-t^2/4 := by nlinarith [ht.2]
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  unfold weight
  exact ⟨by positivity, mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one hv (by nlinarith [sq_nonneg t]) (by linarith))⟩

lemma area_inc (hd : 2 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
    0 ≤ area d b - area d a ∧ area d b - area d a ≤ (b-a)*b^(d-1) := by
  unfold area
  rw [intervalIntegral.integral_interval_sub_left ((wc hd).intervalIntegrable ..)
    ((wc hd).intervalIntegrable ..)]
  constructor
  · exact intervalIntegral.integral_nonneg hab fun t ht =>
      (weight_bounds hd ⟨ha.trans ht.1, ht.2.trans hb⟩).1
  · have h := intervalIntegral.integral_mono_on (μ := volume) hab ((wc hd).intervalIntegrable ..)
      (intervalIntegrable_const (c := b^(d-1))) fun t ht =>
      (weight_bounds hd ⟨ha.trans ht.1,ht.2.trans hb⟩).2.trans
        (pow_le_pow_left₀ (ha.trans ht.1) ht.2 _)
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using h

lemma area_low (hd : 2 ≤ d) :
    ∃ k : ℝ, 0 < k ∧ ∀ r ∈ Icc (0:ℝ) 2, k*r^d ≤ area d r := by
  let u := (1/2:ℝ)^(((d:ℝ)-2)/2)
  have hu : 0 < u := by unfold u; positivity
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨u/((d:ℝ)*2^d), by positivity, fun r hr => ?_⟩
  have hr' : 0 ≤ r/2 := by linarith [hr.1]
  have h := intervalIntegral.integral_mono_on hr'
    (show IntervalIntegrable (fun t : ℝ => u*t^(d-1)) volume 0 (r/2) from
      Continuous.intervalIntegrable (by fun_prop) ..) ((wc hd).intervalIntegrable ..)
    (fun t ht => by
      have ht' := ht.1
      rw [weight, mul_comm u]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1/2)
        (by nlinarith [ht.2,hr.2]) (by linarith)) (pow_nonneg ht' _))
  rw [intervalIntegral.integral_const_mul, integral_pow, show d-1+1 = d by omega,
    zero_pow (by omega : d ≠ 0), sub_zero, ← Nat.cast_succ, show (d-1).succ = d by omega, div_pow] at h
  refine le_trans ?_ (le_trans h (sub_nonneg.mp (area_inc hd hr' (by linarith [hr.1]) hr.2).1))
  exact le_of_eq (by ring)


open Filter Topology

def vol (d : ℕ) (r : ℝ) := factor d * area d r

lemma vol_cont (hd : 2 ≤ d) : Continuous (vol d) :=
  continuous_const.mul (intervalIntegral.continuous_primitive (wc hd).intervalIntegrable 0)

lemma vol_zero (d : ℕ) : vol d 0 = 0 := by simp [vol,area]

lemma cap_full (hd : 2 ≤ d) : (surf d).real univ = vol d 2 := by
  let z : Surf d := ⟨axis d, by rw [mem_sphere, dist_zero_right, axis_unit]⟩
  let y : Surf d := ⟨-z.val, by rw [mem_sphere, dist_zero_right, norm_neg, norm_eq_of_mem_sphere]⟩
  have hz : (surf d).real (ball z 2) = vol d 2 := cap hd z ⟨by norm_num, le_rfl⟩
  apply le_antisymm _ (hz ▸ measureReal_mono (subset_univ (ball z 2)))
  have ht : Tendsto (fun t => vol d 2 + vol d t) (𝓝[>] 0) (𝓝 (vol d 2)) := by
    simpa only [vol_zero, add_zero] using (tendsto_const_nhds (x := vol d 2)).add
      ((vol_cont hd).continuousWithinAt (x := 0) (s := Ioi 0))
  apply ge_of_tendsto ht
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 2 by norm_num)] with t ht
  have h : univ ⊆ ball z 2 ∪ ball y t := by
    intro x _
    by_cases hx : dist x z < 2
    · exact Or.inl hx
    right
    rw [mem_ball, Subtype.dist_eq, dist_eq_norm, show y.val = -z.val from rfl, sub_neg_eq_add]
    rw [Subtype.dist_eq, dist_eq_norm] at hx
    have h1 := parallelogram_law_with_norm ℝ x.val z.val
    rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere] at h1
    nlinarith [ht.1, norm_nonneg (x.val + z.val)]
  calc
    _ ≤ _ := measureReal_mono (μ := surf d) h
    _ ≤ _ := measureReal_union_le _ _
    _ = _ := congrArg₂ (· + ·) hz (cap hd y ⟨ht.1.le,ht.2⟩)

lemma cap_min (hd : 2 ≤ d) (z : Surf d) {r : ℝ} (hr : 0 ≤ r) :
    (surf d).real (ball z r) = vol d (min r 2) := by
  rcases le_or_gt r 2 with h|h
  · rw [min_eq_left h]; exact cap hd z ⟨hr,h⟩
  rw [min_eq_right h.le, show ball z r = univ from
    eq_univ_of_forall fun y => (diameter y z).trans_lt h, cap_full hd]

lemma fac_pos (hd : 2 ≤ d) : 0 < factor d := by
  let z : Surf d := ⟨axis d, by rw [mem_sphere, dist_zero_right, axis_unit]⟩
  have h : 0 < (surf d).real (ball z 1) :=
    ENNReal.toReal_pos (isOpen_ball.measure_ne_zero _ ⟨z, mem_ball_self one_pos⟩) (by finiteness)
  rw [cap hd z (by constructor <;> norm_num)] at h
  have hv := (area_inc hd le_rfl (show (0:ℝ) ≤ 1 by norm_num) (by norm_num)).1
  have h0 : area d 0 = 0 := by simp [area]
  rw [h0, sub_zero] at hv
  exact pos_of_mul_pos_left h hv

structure Bounds (d : ℕ) where
  dim : 2 ≤ d
  l : ℝ
  pos : 0 < l
  low : ∀ t ∈ Icc (0:ℝ) 2, l*t^d ≤ vol d t

lemma bounds (hd : 2 ≤ d) : Nonempty (Bounds d) := by
  obtain ⟨k,hk,h⟩ := area_low hd
  have hf := fac_pos hd
  exact ⟨⟨hd,factor d*k,by positivity,fun r hr => by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h r hr) hf.le⟩⟩

namespace Bounds

variable (p : Bounds d)

lemma vp {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 2) (q : Bounds d) : 0 < vol d t :=
  (mul_pos q.pos (pow_pos ht d)).trans_le (q.low t ⟨ht.le,ht2⟩)

lemma top {t : ℝ} (ht : 0 ≤ t) (ht2 : t ≤ 2) (q : Bounds d) : vol d t ≤ factor d*t^d := by
  have h := (area_inc q.dim le_rfl ht ht2).2
  rw [show area d 0 = 0 by simp [area], sub_zero, sub_zero, ← pow_succ',
    show d-1+1 = d by have := q.dim; omega] at h
  exact mul_le_mul_of_nonneg_left h (fac_pos q.dim).le

def B (d : ℕ) := 4 * factor d * 3^(d-1)

lemma shell_vol (z : Surf d) {R u : ℝ} (hR : 0 < R) (hR2 : R ≤ 2) (hu : 0 < u)
    (huR : u ≤ 2*R) (q : Bounds d) :
    (surf d).real (ball z (R+u) \ ball z (max (R-u) 0)) ≤
      2 * factor d * u * (3*R)^(d-1) := by
  let a := max (R-u) 0
  let b := min (R+u) 2
  have ha : 0 ≤ a := le_max_right _ _
  have hab : a ≤ b := by
    unfold a b
    exact max_le (le_min (by linarith) (by linarith)) (le_min (by linarith) (by norm_num))
  have hb : b ≤ 2 := min_le_right _ _
  have ht : b ≤ R+u := min_le_left _ _
  have hv : a ≤ 2 := hab.trans hb
  rw [measureReal_sdiff (ball_subset_ball (hab.trans ht)) measurableSet_ball,
    cap_min q.dim z (by linarith),cap q.dim z ⟨ha,hv⟩]
  change factor d*area d b - factor d*area d a ≤ _
  rw [← mul_sub, show 2*factor d*u*(3*R)^(d-1) = factor d*(2*u*(3*R)^(d-1)) by ring]
  apply mul_le_mul_of_nonneg_left _ (fac_pos q.dim).le
  exact (area_inc q.dim ha hab hb).2.trans (mul_le_mul (by linarith [show R-u ≤ a from le_max_left _ _])
    (pow_le_pow_left₀ (ha.trans hab) (by linarith) _) (pow_nonneg (ha.trans hab) _) (by positivity))

end Bounds

def hit (c : Bool) (s r : ℝ) := if c then s ≤ r else s < r

def num (x : Finset (Surf d)) (z : Surf d) (r : ℝ) (c : Bool := false) : ℝ :=
  ∑ i ∈ x, if hit c (dist z i) r then (1:ℝ) else 0

lemma num_card (x : Finset (Surf d)) (z : Surf d) (r : ℝ) (c : Bool) :
    num x z r c = ((x.filter fun i => hit c (dist z i) r).card : ℝ) := by
  simp only [num, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma hit_lt {s r : ℝ} (c : Bool) (h : s < r) : hit c s r := by
  cases c <;> simp [hit,h,h.le]

lemma hit_le {s r : ℝ} {c : Bool} (h : hit c s r) : s ≤ r := by
  cases c <;> simp [hit] at h <;> first | exact h | exact h.le

lemma num_int (x : Finset (Surf d)) (t : ℝ) : Integrable (fun y => num x y t false) (surf d) := by
  unfold num
  refine integrable_finsetSum _ fun i _ => ?_
  refine ((integrable_const (μ := surf d) (1:ℝ)).indicator
    (measurableSet_ball (x := i) (ε := t))).congr ?_
  filter_upwards with y
  simp [indicator,hit,mem_ball]

def avgNum (x : Finset (Surf d)) (z : Surf d) (r t : ℝ) :=
  ∫ y in ball z r, num x y t false ∂surf d

lemma sum_balls (s : Finset (Surf d)) (a : ℝ)
    (U : Set (Surf d)) :
    (∫ y in U, ∑ i ∈ s, (ball i a).indicator (fun _ => (1 : ℝ)) y ∂surf d) =
      ∑ i ∈ s, (surf d).real (ball i a ∩ U) := by
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_indicator measurableSet_ball, setIntegral_const, measureReal_restrict_apply measurableSet_ball, smul_eq_mul, mul_one]
  · exact fun i _ => (integrable_const _).indicator measurableSet_ball

lemma num_sum (x : Finset (Surf d)) (z : Surf d) (r t : ℝ) :
    avgNum x z r t = ∑ i ∈ x, (surf d).real (ball i t ∩ ball z r) := by
  rw [← sum_balls]
  unfold avgNum
  apply setIntegral_congr_fun measurableSet_ball
  intro y _
  simp [num, hit, indicator, mem_ball]


variable {x : Finset (Surf d)} {a b r R t L : ℝ}

def crowd (x : Finset (Surf d)) (b L : ℝ) :=
  ∀ y, num x y b false ≤ L * vol d b

def border (x : Finset (Surf d)) (z : Surf d) (R t : ℝ) :=
  x.filter fun i => |dist z i - R| ≤ t

def K (d : ℕ) := 2 * factor d * 3^(d-1)

lemma Kp (hd : 2 ≤ d) : 0 < K d := by
  have := fac_pos hd
  unfold K
  positivity

set_option maxHeartbeats 800000 in
lemma border_le (p : Bounds d) (hb : 0 < b) (hbR : b ≤ R) (hR : R ≤ 2)
    (hL : 0 ≤ L) (h : crowd x b L) (z : Surf d) (ht : 0 ≤ t) (htR : t ≤ R) :
    ((border x z R t).card : ℝ) ≤ K d * L * (t+b) * R^(d-1) := by
  let U := ball z (R+(t+b)) \ ball z (max (R-(t+b)) 0)
  let s := border x z R t
  have hsub (i : Surf d) (hi : i ∈ s) : ball i b ⊆ U := by
    have hs := abs_le.mp (Finset.mem_filter.mp hi).2
    intro y hy
    rw [mem_ball] at hy
    constructor
    · rw [mem_ball]
      linarith [dist_triangle y i z, dist_comm i z,hs.2]
    · rw [mem_ball,not_lt]
      exact max_le (by linarith [dist_triangle z y i,dist_comm y z,hs.1]) dist_nonneg
  have hv := p.vp hb (hbR.trans hR)
  have he : (∫ y in U, ∑ i ∈ s, (ball i b).indicator (fun _ => (1:ℝ)) y ∂surf d) =
      (s.card:ℝ)*vol d b := by
    rw [sum_balls]
    refine Eq.trans (Finset.sum_congr rfl (g := fun _ => vol d b) fun i hi => ?_)
      (by simp)
    rw [inter_eq_self_of_subset_left (hsub i hi)]
    exact cap p.dim i ⟨hb.le,hbR.trans hR⟩
  have hi : IntegrableOn (fun y => ∑ i ∈ s, (ball i b).indicator
      (fun _ => (1:ℝ)) y) U (surf d) :=
    integrable_finsetSum _ fun _ _ => (integrable_const _).indicator measurableSet_ball
  have hpt (y : Surf d) : (∑ i ∈ s, (ball i b).indicator (fun _ => (1:ℝ)) y) ≤
      L * vol d b := by
    refine le_trans ?_ (h y)
    calc
      _ ≤ ∑ i ∈ x, (ball i b).indicator (fun _ => (1:ℝ)) y :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => indicator_nonneg (fun _ _ => zero_le_one) _)
      _ = _ := by simp [num, indicator, hit, mem_ball]
  have hh := integral_mono hi (integrable_const (L*vol d b)) hpt
  rw [he, setIntegral_const, smul_eq_mul] at hh
  apply le_of_mul_le_mul_right _ hv
  refine hh.trans ?_
  have hu : (surf d).real U ≤ 2 * factor d * (t+b) * (3*R)^(d-1) :=
    p.shell_vol z (hb.trans_le hbR) hR (by linarith) (by linarith)
  refine (mul_le_mul_of_nonneg_right hu (mul_nonneg hL hv.le)).trans_eq ?_
  rw [mul_pow,K]
  ring

lemma bulk (p : Bounds d) (hb : 0 < b) (hbr : b ≤ r) (hr : r ≤ 2)
    (hL : 0 ≤ L) (h : crowd x b L) (z : Surf d) (c : Bool) :
    num x z r c ≤ 2*K d*L*r^d := by
  have hp := hb.trans_le hbr
  rw [num_card]
  have hs : (x.filter fun i => hit c (dist z i) r) ⊆ border x z r r := by
    intro i hi
    have ht := hit_le (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,abs_le.mpr
      ⟨by linarith [dist_nonneg (x := z) (y := i)],by linarith⟩⟩
  refine (Nat.cast_le.mpr (Finset.card_le_card hs)).trans
    ((border_le p hb hbr hr hL h z hp.le le_rfl).trans ?_)
  have := Kp p.dim
  calc
    _ ≤ K d*L*(r+r)*r^(d-1) := by gcongr
    _ = _ := by
      rw [show r+r = 2*r by ring, mul_assoc _ (2*r), mul_assoc 2 r, ← pow_succ',
        show d-1+1 = d by have := p.dim; omega]
      ring

lemma bd_sum (x : Finset (Surf d)) (z : Surf d) (R t : ℝ) (f : Surf d → ℝ)
    (u : ℝ) (hf : ∀ i, |f i| ≤ u) (he : ∀ i, t < |dist z i - R| → f i = 0) :
    |∑ i ∈ x, f i| ≤ ((border x z R t).card:ℝ)*u := by
  rw [← Finset.sum_subset (f := f) (show border x z R t ⊆ x from Finset.filter_subset _ _)
    (fun i hi hn => he i (lt_of_not_ge fun h => hn (Finset.mem_filter.mpr ⟨hi,h⟩)))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum (s := border x z R t) (fun i _ => hf i)
lemma smooth (p : Bounds d) (hb : 0 < b) (hbR : b ≤ R) (hR : R ≤ 2)
    (hL : 0 ≤ L) (h : crowd x b L) (z : Surf d) (ht : 0 < t) (htR : t ≤ R)
    (c : Bool) :
    |avgNum x z R t - vol d t * num x z R c| ≤
      K d*L*(t+b)*R^(d-1) * vol d t := by
  rw [num_sum,num,Finset.mul_sum,← Finset.sum_sub_distrib]
  have hv := p.vp ht (htR.trans hR)
  apply le_trans _ (mul_le_mul_of_nonneg_right (border_le p hb hbR hR hL h z ht.le htR) hv.le)
  apply bd_sum
  · intro i
    have hm : (surf d).real (ball i t ∩ ball z R) ≤ vol d t :=
      (measureReal_mono inter_subset_left).trans_eq (cap p.dim _ ⟨ht.le,htR.trans hR⟩)
    have hn : 0 ≤ (surf d).real (ball i t ∩ ball z R) := measureReal_nonneg
    split <;> rw [abs_le] <;> constructor <;> linarith
  · intro i hi
    rcases lt_abs.mp hi with h1|h1
    · have he : ball i t ∩ ball z R = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro y ⟨h2,h3⟩
        rw [mem_ball] at h2 h3
        linarith [dist_triangle z y i,dist_comm y z]
      rw [he,measureReal_empty,ite_eq_right (fun h => by linarith [hit_le h]),mul_zero,sub_zero]
    · have he : ball i t ⊆ ball z R := by
        intro y h2
        rw [mem_ball] at h2 ⊢
        linarith [dist_triangle y i z,dist_comm z i]
      rw [inter_eq_self_of_subset_left he,ite_eq_left (hit_lt c (by linarith)), mul_one, sub_eq_zero]
      exact cap p.dim _ ⟨ht.le,htR.trans hR⟩


def sep (x : Finset (Surf d)) (a : ℝ) := ∀ i ∈ x, ∀ j ∈ x, i ≠ j → 2*a ≤ dist i j

lemma sep_crowd (p : Bounds d) (ha : 0 < a) (ha2 : a ≤ 2) (hs : sep x a) :
    crowd x a ((a^d)⁻¹ / p.l) := by
  intro y
  have hl := p.pos
  rw [num_card]
  calc
    _ ≤ (1:ℝ) := by
      norm_cast
      apply Finset.card_le_one.mpr
      intro i hi j hj
      have hi' : dist y i < a := by simpa [hit] using (Finset.mem_filter.mp hi).2
      have hj' : dist y j < a := by simpa [hit] using (Finset.mem_filter.mp hj).2
      by_contra hij
      linarith [hs i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij,dist_triangle i y j,dist_comm y i]
    _ = (a^d)⁻¹ / p.l * (p.l * a^d) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (p.low a ⟨ha.le,ha2⟩) (by positivity)

def spacing (d N : ℕ) := (N:ℝ)^(-(1:ℝ)/d)

lemma sp (hd : 2 ≤ d) (hn : 2 ≤ N) :
    0 < spacing d N ∧ spacing d N ≤ 1 ∧ (spacing d N ^ d)⁻¹ = N := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn0 : (0:ℝ) < N := by linarith
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  unfold spacing
  refine ⟨by positivity,Real.rpow_le_one_of_one_le_of_nonpos hn' (by
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hd'.le),?_⟩
  rw [← Real.rpow_mul_natCast hn0.le, div_mul_cancel₀ _ hd'.ne', Real.rpow_neg_one, inv_inv]

lemma space_dim (d : ℕ) : Module.finrank ℝ (Space d) = d+1 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × Vect d)).finrank_eq, Module.finrank_prod]
  simp [Vect,add_comm]




def iso (d : ℕ) : Space d ≃ₗᵢ[ℝ] Vect (d+1) :=
  ((stdOrthonormalBasis ℝ (Space d)).reindex (finCongr (space_dim d))).repr

abbrev Raw (d : ℕ) := Fin (d+1) → ℝ

def coords (x : Surf d) : Raw d := WithLp.ofLp (iso d x.val)

lemma coords_unit (x : Surf d) : ∑ k, (coords x k)^2 = 1 := by
  have h : iso d x.val ∈ sphere 0 1 := by
    rw [mem_sphere,dist_zero_right,(iso d).norm_map,norm_eq_of_mem_sphere]
  rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one,mem_ofPred,one_pow] at h
  exact h

lemma coords_inj (d : ℕ) : Function.Injective (coords (d := d)) := by
  intro x y h
  exact Subtype.ext ((iso d).injective (congrArg (WithLp.toLp 2) h))

def liftPt (x : Raw d) (h : ∑ k, (x k)^2 = 1) : Surf d :=
  ⟨(iso d).symm (WithLp.toLp 2 x),by
    rw [mem_sphere,dist_zero_right,(iso d).symm.norm_map,EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs,sq_abs,h]⟩

lemma coords_lift (x : Raw d) (h : ∑ k, (x k)^2 = 1) : coords (liftPt x h) = x := by
  simp [coords,liftPt]

def chord (x y : Raw d) := Real.sqrt (∑ k, (x k-y k)^2)

lemma dist_chord (x y : Surf d) : dist x y = chord (coords x) (coords y) := by
  rw [Subtype.dist_eq, ← (iso d).dist_map x.val y.val,EuclideanSpace.dist_eq]
  simp [Real.dist_eq,sq_abs,chord,coords]

variable {s c h u v m n : ℝ} {y z : Surf d} {A B D : Finset (Surf d)}

-- Measure distances in units of a. A self interaction is zero for positive s.
def w (s a : ℝ) (z y : Surf d) := (dist z y / a)^(-s)
def row (s a : ℝ) (x : Finset (Surf d)) (z : Surf d) := ∑ y ∈ x, w s a z y
def E (s a : ℝ) (x : Finset (Surf d)) := ∑ z ∈ x, row s a x z

def Best (s : ℝ) (x : Finset (Surf d)) :=
  ∀ a : ℝ, 0 < a → ∀ y : Finset (Surf d), y.card = x.card → E s a x ≤ E s a y

lemma w0 (hs : 0 < s) (a : ℝ) (z : Surf d) : w s a z z = 0 := by
  simp [w, Real.zero_rpow (neg_ne_zero.mpr hs.ne')]

lemma wp (s : ℝ) (ha : 0 < a) (z y : Surf d) : 0 ≤ w s a z y :=
  Real.rpow_nonneg (div_nonneg dist_nonneg ha.le) _

lemma Ep (s : ℝ) (ha : 0 < a) (x : Finset (Surf d)) : 0 ≤ E s a x :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => wp s ha i j

lemma E_union (s a : ℝ) (hd : Disjoint A B) :
    E s a (A ∪ B) = E s a A + E s a B + 2 * ∑ z ∈ A, row s a B z := by
  have he : (∑ z ∈ B, row s a A z) = ∑ z ∈ A, row s a B z := by
    unfold row
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [w, w, dist_comm]
  have hu (z : Surf d) : row s a (A ∪ B) z = row s a A z + row s a B z :=
    Finset.sum_union hd
  simp only [E, Finset.sum_union hd, hu, Finset.sum_add_distrib, he]
  ring

lemma E_le_union (s : ℝ) (ha : 0 < a) (hd : Disjoint A B) :
    E s a A + E s a B ≤ E s a (A ∪ B) := by
  rw [E_union s a hd]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => wp s ha i j))

lemma E_insert (hs : 0 < s) (a : ℝ) (hz : z ∉ A) :
    E s a (insert z A) = E s a A + 2 * row s a A z := by
  have hd : Disjoint ({z} : Finset (Surf d)) A := Finset.disjoint_singleton_left.mpr hz
  rw [← Finset.singleton_union, E_union s a hd]
  simp [E,row,w0 hs]

lemma sep.sub (h : sep x a) (hA : A ⊆ x) : sep A a :=
  fun i hi j hj => h i (hA hi) j (hA hj)

def Bounds.P (p : Bounds d) := 2*K d / p.l
lemma Bounds.Pp (p : Bounds d) : 0 < p.P :=
  div_pos (mul_pos (by norm_num) (Kp p.dim)) p.pos

lemma pack (p : Bounds d) (ha : 0 < a) (ha2 : a ≤ 2) (hx : sep x a)
    (z : Surf d) (ht : 1 ≤ t) (cl : Bool) :
    num x z (t*a) cl ≤ p.P*t^d := by
  have hl := p.pos
  have hk := Kp p.dim
  have hta := le_mul_of_one_le_left ha.le ht
  let r := min (t*a) 2
  have hb := bulk p ha (le_min hta ha2) (min_le_right _ _) (by positivity)
    (sep_crowd p ha ha2 hx) z true
  have hsub : num x z (t*a) cl ≤ num x z r true := by
    rw [num_card,num_card]
    refine Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro i hi
    obtain ⟨hi,hc⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi,by simpa [hit,r] using
      (le_min (hit_le hc) (diameter z i))⟩
  refine hsub.trans (hb.trans ?_)
  calc
    _ ≤ 2*K d*((a^d)⁻¹/p.l)*(t*a)^d := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (ha.trans_le (le_min hta ha2)).le (min_le_left _ _) _) (by positivity)
    _ = p.P*t^d := by rw [mul_pow,Bounds.P]; field_simp

lemma spow {d : ℕ} (hs : (d:ℝ) < s) : 0 < s :=
  lt_of_le_of_lt (Nat.cast_nonneg d) hs

def Bounds.H (p : Bounds d) (s : ℝ) :=
  p.P * 2^d / (1 - (2:ℝ)^((d:ℝ)-s))

lemma Bounds.Hp (p : Bounds d) (hs : (d:ℝ) < s) : 0 < p.H s :=
  div_pos (mul_pos p.Pp (by positivity)) (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hs)))

-- Split at twice the radius. The far term has ratio 2^(d-s) less than one.
set_option maxHeartbeats 900000 in
lemma tail (p : Bounds d) (hs : (d:ℝ) < s) (ha : 0 < a) (ha2 : a ≤ 2)
    (hx : sep x a) (z : Surf d) (ht : 1 ≤ t) (hz : ∀ y ∈ x, t*a ≤ dist z y) :
    row s a x z ≤ p.H s * t^((d:ℝ)-s) := by
  have ht' := zero_lt_one.trans_le ht
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (2/(t*a)) (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ (by positivity)] at hk
  induction k generalizing t x with
  | zero =>
    have he : x = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy => by
      rw [pow_zero,one_mul] at hk
      exact (hk.trans_le ((hz y hy).trans (diameter z y))).false
    rw [he,row,Finset.sum_empty]
    exact mul_nonneg (p.Hp hs).le (Real.rpow_nonneg ht'.le _)
  | succ k ih =>
    let f := fun y : Surf d => dist z y < 2*t*a
    have h2t : 1 ≤ 2*t := by linarith
    have hne : ((x.filter f).card:ℝ) ≤ p.P*(2*t)^d := by
      have hp := pack p ha ha2 hx z h2t false
      rw [num_card] at hp
      simpa only [hit,Bool.false_eq_true,↓reduceIte,f] using hp
    have hnear : row s a (x.filter f) z ≤ p.P*(2*t)^d*t^(-s) := by
      calc
        _ ≤ ∑ _y ∈ x.filter f, t^(-s) := Finset.sum_le_sum fun y hy =>
          Real.rpow_le_rpow_of_nonpos ht'
            ((le_div_iff₀ ha).mpr (hz y (Finset.mem_filter.mp hy).1)) (neg_nonpos.mpr (spow hs).le)
        _ ≤ _ := by
          rw [Finset.sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hne (by positivity)
    have hfar : row s a (x.filter fun y => ¬f y) z ≤ p.H s * (2*t)^((d:ℝ)-s) := by
      have hsep := hx.sub (show (x.filter fun y => ¬f y) ⊆ x from Finset.filter_subset _ _)
      have hbound : 2 < (2:ℝ)^k*(2*t*a) := by
        rw [pow_succ] at hk
        rw [show (2:ℝ)^k*(2*t*a) = 2^k*2*(t*a) by ring]
        exact hk
      apply ih hsep h2t
      all_goals first
        | exact fun y hy => le_of_not_gt (Finset.mem_filter.mp hy).2
        | exact hbound
        | exact mul_pos (by norm_num : (0:ℝ) < 2) ht'
    rw [row,← Finset.sum_filter_add_sum_filter_not x f]
    refine (add_le_add hnear hfar).trans ?_
    have hq : (2:ℝ)^((d:ℝ)-s) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hs)
    have hid : p.H s * (1 - (2:ℝ)^((d:ℝ)-s)) = p.P*2^d :=
      div_mul_cancel₀ _ (sub_pos.mpr hq).ne'
    have he : t^((d:ℝ)-s) = t^d * t^(-s) := by
      rw [sub_eq_add_neg,Real.rpow_add ht',Real.rpow_natCast]
    rw [mul_pow,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) ht'.le,he]
    linarith only [congrArg (fun r => r*t^d*t^(-s)) hid]

lemma small_tail (p : Bounds d) (hs : (d:ℝ) < s) {e : ℝ} (he : 0 < e) :
    ∃ U : ℝ, 1 ≤ U ∧ p.H s * U^((d:ℝ)-s) < e := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hs)).const_mul (p.H s)
  rw [mul_zero] at h
  simp only [neg_sub] at h
  exact ((eventually_ge_atTop (1:ℝ)).and (h.eventually (gt_mem_nhds he))).exists

lemma E_bound (p : Bounds d) (hs : (d:ℝ) < s) (ha : 0 < a) (ha2 : a ≤ 2)
    (hx : sep x a) : E s a x ≤ x.card * p.H s := by
  have h (z : Surf d) (hz : z ∈ x) : row s a x z ≤ p.H s := by
    have ht := tail p hs ha ha2 (hx.sub (Finset.erase_subset z x)) z le_rfl
      (fun y hy => by
        obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
        linarith [hx z hz y hy (Ne.symm hne)])
    rw [Real.one_rpow,mul_one] at ht
    have he := Finset.sum_erase_add x (w s a z) hz
    rw [w0 (spow hs), add_zero] at he
    rwa [row,he] at ht
  simpa only [E,Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum (s := x) (g := fun _ => p.H s) h


lemma hole (p : Bounds d) (z : Surf d) (ha : 0 < a) (ha2 : a ≤ 2)
    (hv : (x.card:ℝ)*(factor d*a^d) < vol d 2) :
    ∃ y : Surf d, ∀ i ∈ x, a ≤ dist y i := by
  by_contra! hn
  have hh : ball z 2 ⊆ ⋃ i ∈ x, ball i a := by
    intro y _
    obtain ⟨i,hi,hy⟩ := hn y
    exact mem_iUnion₂.mpr ⟨i,hi,mem_ball.mpr hy⟩
  refine hv.not_ge ?_
  calc
    _ = (surf d).real (ball z 2) := (cap p.dim z ⟨by norm_num,le_rfl⟩).symm
    _ ≤ _ := measureReal_mono hh (measure_ne_top (surf d) _)
    _ ≤ ∑ i ∈ x, (surf d).real (ball i a) := measureReal_biUnion_finset_le x (fun i => ball i a)
    _ ≤ ∑ _i ∈ x, factor d*a^d := Finset.sum_le_sum fun i _ =>
      (cap p.dim i ⟨ha.le,ha2⟩).trans_le (p.top ha.le ha2)
    _ = _ := by simp

lemma near_pair (hn : 2 ≤ x.card) :
    ∃ i ∈ x, ∃ j ∈ x, i ≠ j ∧ sep x (dist i j / 2) := by
  let F := (x ×ˢ x).filter fun ij => ij.1 ≠ ij.2
  have hF : F.Nonempty := by
    obtain ⟨i,j,hi,hj,h⟩ := Finset.one_lt_card_iff.mp hn
    exact ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,h⟩⟩
  obtain ⟨⟨i,j⟩,hij,hm⟩ := Finset.exists_min_image F (fun ij => dist ij.1 ij.2) hF
  obtain ⟨hij,hn⟩ := Finset.mem_filter.mp hij
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
  refine ⟨i,hi,j,hj,hn,fun u hu v hv huv => ?_⟩
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact hm (u,v) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu,hv⟩,huv⟩)

lemma move (hs : 0 < s) (ha : 0 < a) (hx : Best s x) (hz : z ∈ x) (hy : y ∉ x) :
    row s a (x.erase z) z ≤ row s a (x.erase z) y := by
  have hye : y ∉ x.erase z := fun h => hy (Finset.mem_of_mem_erase h)
  have hb := hx a ha (insert y (x.erase z)) (by
    rw [Finset.card_insert_of_notMem hye, Finset.card_erase_add_one hz])
  have he := E_insert hs a (Finset.notMem_erase z x)
  rw [Finset.insert_erase hz] at he
  rw [he,E_insert hs a hye] at hb
  linarith only [hb]

lemma mass (hd : 2 ≤ d) (hn : 2 ≤ N) (c : ℝ) :
    (N:ℝ) * (c * spacing d N)^d = c^d := by
  have ⟨hh,_,he⟩ := sp hd hn
  rw [mul_pow,← he,mul_left_comm,inv_mul_cancel₀ (pow_pos hh _).ne',mul_one]

lemma choose_small {F : ℝ → ℝ} {B : ℝ} (hf : ContinuousAt F 0) (h : F 0 < B) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ F t < B := by
  have ho : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t ≤ 1 ∧ F t < B := by
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num),
      hf.continuousWithinAt.eventually (gt_mem_nhds h)] with t ht hb
    exact ⟨ht.1,ht.2,hb⟩
  exact ho.exists

set_option maxHeartbeats 900000 in
lemma separated (p : Bounds d) (hs : (d:ℝ) < s) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ x : Finset (Surf d), 2 ≤ x.card → Best s x →
      sep x (c * spacing d x.card) := by
  have hd := p.dim
  have hv := p.vp (show (0:ℝ) < 2 by norm_num) le_rfl
  obtain ⟨b,hb,hb1,hb'⟩ := choose_small (F := fun t => factor d*t^d) (B := vol d 2)
    (by fun_prop) (by simpa [zero_pow (by omega : d ≠ 0)] using hv)
  obtain ⟨U,hU,hU'⟩ := small_tail p hs (show (0:ℝ) < 2^(-s) by positivity)
  have hu := zero_lt_one.trans_le hU
  refine ⟨b/U,by positivity,(div_le_one hu).mpr (hb1.trans hU),fun x hn hx => ?_⟩
  obtain ⟨i,hi,j,hj,hij,hsep⟩ := near_pair hn
  let a := dist i j / 2
  have ha : 0 < a := half_pos (dist_pos.mpr hij)
  have ha2 : a ≤ 2 := by unfold a; linarith [diameter i j]
  suffices h : b/U*spacing d x.card ≤ a from
    fun u hu v hv huv => (by linarith only [h] : 2*(b/U*spacing d x.card) ≤ 2*a).trans
      (hsep u hu v hv huv)
  by_contra! hc
  obtain ⟨hh,hh1,_⟩ := sp hd hn
  have hbh : b*spacing d x.card ≤ 2 := by nlinarith
  have hvol : (x.card:ℝ)*(factor d*(b*spacing d x.card)^d) < vol d 2 := by
    rw [mul_left_comm,mass hd hn]
    exact hb'
  obtain ⟨y,hy⟩ := hole p i (mul_pos hb hh) hbh hvol
  have hya : ∀ z ∈ x, U*a ≤ dist y z := by
    intro z hz
    apply le_trans _ (hy z hz)
    rw [div_mul_eq_mul_div,lt_div_iff₀ hu,mul_comm a U] at hc
    exact hc.le
  have hyx : y ∉ x := fun h => by
    have h' := hya y h
    rw [dist_self] at h'
    exact (mul_pos hu ha).not_ge h'
  have hmin : w s a i j = 2^(-s) := by
    have he : dist i j / a = 2 := (div_eq_iff ha.ne').mpr (by unfold a; ring)
    rw [w,he]
  refine hU'.not_ge ?_
  calc
    _ = w s a i j := hmin.symm
    _ ≤ row s a (x.erase i) i := Finset.single_le_sum (fun k _ => wp s ha i k)
      (Finset.mem_erase.mpr ⟨hij.symm,hj⟩)
    _ ≤ _ := move (spow hs) ha hx hi hyx
    _ ≤ _ := tail p hs ha ha2 (hsep.sub (Finset.erase_subset i x)) y hU
      (fun z hz => hya z (Finset.mem_of_mem_erase hz))

structure Good (s c a : ℝ) (x : Finset (Surf d)) : Prop where
  hn : 2 ≤ x.card
  best : Best s x
  pos : 0 < a
  small : a ≤ 2
  apart : sep x a
  size : (x.card:ℝ)*a^d = c^d

lemma Good.inv_size (hx : Good s c a x) (hc : 0 < c) :
    (a^d)⁻¹ = x.card / c^d := by
  have ha := hx.pos
  rw [eq_div_iff (pow_pos hc d).ne',← hx.size,mul_left_comm,inv_mul_cancel₀ (pow_pos ha _).ne',mul_one]

lemma Good.crowded (hx : Good s c a x) (p : Bounds d) (hc : 0 < c) :
    crowd x a ((x.card:ℝ)/(c^d*p.l)) := by
  have h := sep_crowd p hx.pos hx.small hx.apart
  rwa [hx.inv_size hc,div_div] at h

lemma close (p : Bounds d) (hc : 0 < c) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ (a : ℝ) (x : Finset (Surf d)), 0 < a → 2 ≤ x.card →
    c^d ≤ (x.card:ℝ)*a^d → ∃ i ∈ x, ∃ j ∈ x, i ≠ j ∧ dist i j ≤ U*a := by
  let M := p.P*2^d/c^d+1
  have hd := p.dim
  have hp := p.Pp
  have hM : 1 ≤ M := le_add_of_nonneg_left (by positivity)
  have hm := zero_lt_one.trans_le hM
  have hbig : p.P*2^d < M^d*c^d := by
    rw [← div_lt_iff₀ (by positivity)]
    exact (lt_add_one _).trans_le (le_self_pow₀ hM (by omega : d ≠ 0))
  refine ⟨2*M,by linarith,fun a x ha hn hx => ?_⟩
  obtain ⟨i,hi,j,hj,hij,hsep⟩ := near_pair hn
  refine ⟨i,hi,j,hj,hij,?_⟩
  by_contra! h
  have hma : M*a ≤ 2 := by linarith [diameter i j]
  have hsub : sep x (M*a) := fun u hu v hv huv =>
    (by linarith only [h] : 2*(M*a) ≤ 2*(dist i j/2)).trans (hsep u hu v hv huv)
  have hn' := bulk p (mul_pos hm ha) hma le_rfl (by have := p.pos; positivity)
    (sep_crowd p (mul_pos hm ha) hma hsub) i true
  have hh : num x i 2 true = x.card := by simp [num,hit,diameter]
  rw [hh] at hn'
  have hl := p.pos
  have he : (x.card:ℝ)*(M*a)^d ≤ p.P*2^d := by
    apply (le_div_iff₀ (pow_pos (mul_pos hm ha) d)).mp
    refine hn'.trans_eq ?_
    unfold Bounds.P
    field_simp
  rw [mul_pow,mul_left_comm] at he
  exact hbig.not_ge ((mul_le_mul_of_nonneg_left hx (pow_pos hm d).le).trans he)

-- Each point beyond the prescribed cardinality costs at least g in scaled energy.
-- Remove one endpoint of a close pair until the minimum principle applies.
set_option maxHeartbeats 800000 in
lemma penalty (p : Bounds d) (hs : (d:ℝ) < s) (hc : 0 < c) :
    ∃ g : ℝ, 0 < g ∧ ∀ {a : ℝ} {x : Finset (Surf d)}, Good s c a x →
      ∀ Y : Finset (Surf d), x.card ≤ Y.card →
      E s a x + g*((Y.card:ℝ)-x.card) ≤ E s a Y := by
  obtain ⟨U,hU,hclose⟩ := close p hc
  have hu := zero_lt_one.trans_le hU
  refine ⟨U^(-s),by positivity,fun {a x} hx Y hy => ?_⟩
  have ha := hx.pos
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    rcases hy.eq_or_lt with he|hlt
    · rw [he,sub_self,mul_zero,add_zero]
      exact hx.best a ha Y he.symm
    have hsize : c^d ≤ (Y.card:ℝ)*a^d := hx.size.symm.trans_le
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hy) (pow_pos ha _).le)
    obtain ⟨i,hi,j,hj,hij,hij'⟩ := hclose a Y ha (hx.hn.trans hy) hsize
    have hrow : U^(-s) ≤ row s a (Y.erase i) i := by
      calc
        _ ≤ w s a i j := Real.rpow_le_rpow_of_nonpos (div_pos (dist_pos.mpr hij) ha)
          ((div_le_iff₀ ha).mpr hij') (neg_nonpos.mpr (spow hs).le)
        _ ≤ _ := Finset.single_le_sum (fun k _ => wp s ha i k)
          (Finset.mem_erase.mpr ⟨hij.symm,hj⟩)
    have hcard := Finset.card_erase_add_one hi
    have h1 := ih (Y.erase i) (Finset.erase_ssubset hi) (by omega)
    have he := E_insert (spow hs) a (Finset.notMem_erase i Y)
    rw [Finset.insert_erase hi] at he
    have h2 : ((Y.erase i).card:ℝ)+1 = Y.card := by exact_mod_cast hcard
    linarith only [he,h1,hrow,Real.rpow_pos_of_pos hu (-s),
      congrArg (fun r => U^(-s)*r) h2]


open EuclideanGeometry (inversion dist_inversion_inversion)

lemma turn (z y : Surf d) : ∃ f : Surf d → Surf d, f z = y ∧
    ∀ i j, dist (f i) (f j) = dist i j := by
  let e := (ℝ ∙ (z.val - y.val))ᗮ.reflection
  have he : e z.val = y.val :=
    Submodule.reflection_sub ((norm_eq_of_mem_sphere z).trans (norm_eq_of_mem_sphere y).symm)
  exact ⟨fun i => ⟨e i.val,by
    rw [mem_sphere,dist_zero_right,e.norm_map,norm_eq_of_mem_sphere]⟩,
    Subtype.ext he,fun i j => e.dist_map i.val j.val⟩

lemma inv_unit (C : Space d) (R : ℝ) (hR : R^2 = ‖C‖^2-1)
    (i : Surf d) (hi : i.val ≠ C) : inversion C R i.val ∈ sphere (0 : Space d) 1 := by
  let v := i.val - C
  let m := (R / dist i.val C)^2
  have hv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hi)
  have hm : m*‖v‖^2 = ‖C‖^2-1 := by
    unfold m
    rw [dist_eq_norm,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hv),hR]
  have hi' := norm_add_sq_real v C
  rw [show v+C = i.val from sub_add_cancel _ _,norm_eq_of_mem_sphere] at hi'
  rw [mem_sphere,dist_zero_right]
  change ‖m • v + C‖ = 1
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left]
  linarith only [hm,congrArg (fun w => m*w) hi',congrArg (fun w => m*w) hm]

-- An inversion orthogonal to the unit sphere preserves it. Its exact distance
-- multiplier is continuous at the pole and can take any positive value there.
set_option maxHeartbeats 900000 in
lemma dilate (o : Surf d) {k : ℝ} (hk : 0 < k) :
    ∃ (f : Surf d → Surf d) (G : Surf d × Surf d → ℝ),
      ContinuousAt G (o,o) ∧ G (o,o) = k ∧
      ∀ i j, dist (f i) (f j) = G (i,j)*dist i j := by
  by_cases h : k = 1
  · exact ⟨id,fun _ => 1,continuousAt_const,h.symm,fun _ _ => (one_mul _).symm⟩
  let t := (k+1)/(k-1)
  have hn := sub_ne_zero.mpr h
  have ht : t*(k-1) = k+1 := div_mul_cancel₀ _ hn
  have ht1 : t ≠ 1 := fun he => by rw [he] at ht; linarith
  have he : t^2-1 = k*(1-t)^2 := by linarith only [ht, congrArg (fun u => t*u) ht]
  let C := t • o.val
  have hC : ‖C‖^2 = t^2 := by
    unfold C
    rw [norm_smul,norm_eq_of_mem_sphere,mul_one,Real.norm_eq_abs,sq_abs]
  have hp : 0 < t^2-1 := by
    rw [he]
    exact mul_pos hk (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm ht1)))
  have hc (i : Surf d) : i.val ≠ C := by
    intro hi
    rw [← hi,norm_eq_of_mem_sphere] at hC
    linarith
  let R := √(t^2-1)
  have hR : R^2 = t^2-1 := Real.sq_sqrt hp.le
  have ho : dist o.val C ^ 2 = (1-t)^2 := by
    rw [dist_eq_norm,show o.val-C = (1-t) • o.val by simp only [C,sub_smul,one_smul],
      norm_smul,norm_eq_of_mem_sphere,mul_one,Real.norm_eq_abs,sq_abs]
  let f := fun i : Surf d => (⟨inversion C R i.val,inv_unit C R (by rw [hR,hC]) i (hc i)⟩ : Surf d)
  let G := fun p : Surf d × Surf d => R^2 / (dist p.1.val C * dist p.2.val C)
  refine ⟨f,G,?_,?_,fun i j => dist_inversion_inversion (hc i) (hc j) R⟩
  · exact continuousAt_const.div (show ContinuousAt (fun p : Surf d × Surf d =>
      dist p.1.val C * dist p.2.val C) (o,o) by fun_prop)
      (mul_ne_zero (dist_ne_zero.mpr (hc o)) (dist_ne_zero.mpr (hc o)))
  · change R^2 / (dist o.val C * dist o.val C) = k
    rw [← sq,ho,hR,he,mul_div_cancel_right₀ _ (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm ht1)))]

lemma local_map (d : ℕ) {l k : ℝ} (hl : 0 < l) (hlk : l < k) :
    ∃ b : ℝ, 0 < b ∧ ∀ z y : Surf d, ∃ f : Surf d → Surf d, f z = y ∧
      ∀ i j, dist z i ≤ b → dist z j ≤ b →
      l*dist i j ≤ dist (f i) (f j) ∧ dist (f i) (f j) ≤ k*dist i j := by
  let o : Surf d := ⟨axis d,by rw [mem_sphere,dist_zero_right,axis_unit]⟩
  obtain ⟨m,hlm,hm⟩ := exists_between hlk
  obtain ⟨g,G,hc,hG,hg⟩ := dilate o (hl.trans hlm)
  have he : ∀ᶠ p in 𝓝 (o,o), G p ∈ Ioo l k :=
    hc.eventually (Ioo_mem_nhds (by rwa [hG]) (by rwa [hG]))
  obtain ⟨b,hb,hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨b/2,by positivity,fun z y => ?_⟩
  obtain ⟨u,hu,du⟩ := turn z o
  obtain ⟨v,hv,dv⟩ := turn (g o) y
  refine ⟨fun i => v (g (u i)),(congrArg (fun w => v (g w)) hu).trans hv,fun i j hi hj => ?_⟩
  have h : G (u i,u j) ∈ Ioo l k := hball (show (u i,u j) ∈ ball (o,o) b by
    rw [mem_ball,dist_comm,Prod.dist_eq]
    change max (dist o (u i)) (dist o (u j)) < b
    rw [← hu,du,du]
    exact max_lt (by linarith) (by linarith))
  rw [dv,hg,du]
  exact ⟨mul_le_mul_of_nonneg_right h.1.le dist_nonneg,
    mul_le_mul_of_nonneg_right h.2.le dist_nonneg⟩

variable {e k g U : ℝ}

lemma map_E (hs : 0 < s) (ha : 0 < a) (hl : 0 < b)
    (f : Surf d → Surf d) (h : ∀ i ∈ A, ∀ j ∈ A, b*dist i j ≤ dist (f i) (f j)) :
    (A.image f).card = A.card ∧ E s a (A.image f) ≤ b^(-s)*E s a A := by
  have hin : InjOn f A := by
    intro i hi j hj hij
    have ht := h i hi j hj
    rw [hij,dist_self] at ht
    by_contra hn
    exact (mul_pos hl (dist_pos.mpr hn)).not_ge ht
  refine ⟨Finset.card_image_of_injOn hin,?_⟩
  unfold E row
  rw [Finset.sum_image hin,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.sum_image hin,Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  by_cases he : i = j
  · rw [he,w0 hs,w0 hs,mul_zero]
  rw [w,w,← Real.mul_rpow hl.le (div_nonneg dist_nonneg ha.le),← mul_div_assoc]
  exact Real.rpow_le_rpow_of_nonpos (by have := dist_pos.mpr he; positivity)
    (div_le_div_of_nonneg_right (h i hi j hj) ha.le) (neg_nonpos.mpr hs.le)

def inside (A : Finset (Surf d)) (z : Surf d) (r : ℝ) := ∀ i ∈ A, dist z i ≤ r

set_option maxHeartbeats 800000 in
lemma copy (d : ℕ) (hs : 0 < s) (hk : 0 < k) (he : 0 < e) :
    ∃ b u : ℝ, 0 < b ∧ 0 < u ∧ ∀ (a r : ℝ), 0 < a → 0 < r → r ≤ b →
      ∀ (z y : Surf d) (A : Finset (Surf d)), inside A z r →
      ∃ D : Finset (Surf d), D.card = A.card ∧ inside D y (k*r-u*r) ∧
        E s a D ≤ (k^(-s)+e)*E s a A ∧ (1 < k → sep A a → sep D a) := by
  have hnear : ∀ᶠ l in 𝓝[<] k, 0 < l ∧ l < k ∧ l^(-s) < k^(-s)+e ∧ (1 < k → 1 ≤ l) := by
    have hr : ContinuousAt (fun l : ℝ => l^(-s)) k := Real.continuousAt_rpow_const _ _ (Or.inl hk.ne')
    have h1 : ∀ᶠ l in 𝓝[<] k, 1 < k → 1 ≤ l := by
      by_cases h : 1 < k
      · filter_upwards [Ico_mem_nhdsLT h] with l hl _
        exact hl.1
      · exact Eventually.of_forall fun _ h' => (h h').elim
    filter_upwards [Ioo_mem_nhdsLT hk,hr.continuousWithinAt.eventually
      (gt_mem_nhds (lt_add_of_pos_right (k^(-s)) he)),h1] with l hl hl' hle
    exact ⟨hl.1,hl.2,hl',hle⟩
  obtain ⟨l,hl,hlk,hl',h1⟩ := hnear.exists
  obtain ⟨m,hlm,hm⟩ := exists_between hlk
  obtain ⟨b,hb,hb'⟩ := local_map d hl hlm
  refine ⟨b,k-m,hb,sub_pos.mpr hm,fun a r ha _hr hrb z y A hi => ?_⟩
  obtain ⟨f,hf,h⟩ := hb' z y
  have hlow (i) (hii : i ∈ A) (j) (hjj : j ∈ A) :=
    (h i j ((hi i hii).trans hrb) ((hi j hjj).trans hrb)).1
  obtain ⟨hc,hE⟩ := map_E hs ha hl f hlow
  refine ⟨A.image f,hc,?_,hE.trans (mul_le_mul_of_nonneg_right hl'.le (Ep _ ha A)),?_⟩
  · intro i hii
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hii
    rw [← hf,show k*r-(k-m)*r = m*r by ring]
    exact (h z j (by rw [dist_self]; exact hb.le) ((hi j hj).trans hrb)).2.trans
      (mul_le_mul_of_nonneg_left (hi j hj) (hl.trans hlm).le)
  · intro hK hA i hii j hjj hij
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hii
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hjj
    exact (hA i hi j hj (fun hh => hij (congrArg f hh))).trans
      ((le_mul_of_one_le_left dist_nonneg (h1 hK)).trans (hlow i hi j hj))


def Far (A B : Finset (Surf d)) (b : ℝ) := ∀ i ∈ A, ∀ j ∈ B, b ≤ dist i j

lemma join_bound (p : Bounds d) (hs : (d:ℝ) < s) (ha : 0 < a) (ha2 : a ≤ 2)
    (hU : 1 ≤ U) (he : p.H s * U^((d:ℝ)-s) < e)
    (hb : sep B a) (hf : Far A B (U*a)) :
    (A ∪ B).card = A.card + B.card ∧
    E s a (A ∪ B) ≤ E s a A + E s a B + 2*(A.card:ℝ)*e := by
  have hd : Disjoint A B := Finset.disjoint_left.mpr fun i hi hj => by
    have h := hf i hi i hj
    rw [dist_self] at h
    exact (mul_pos (zero_lt_one.trans_le hU) ha).not_ge h
  refine ⟨Finset.card_union_of_disjoint hd,?_⟩
  have hrow : (∑ z ∈ A, row s a B z) ≤ ∑ _z ∈ A, e := Finset.sum_le_sum
    fun z hz => (tail p hs ha ha2 hb z hU (hf z hz)).trans he.le
  rw [Finset.sum_const,nsmul_eq_mul] at hrow
  rw [E_union s a hd,mul_assoc 2]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hrow (by norm_num))

lemma remove_bound (s : ℝ) (ha : 0 < a) (h : A ⊆ x) :
    E s a A + E s a (x \ A) ≤ E s a x := by
  have hh := E_le_union (A := A) (B := x \ A) s ha Finset.disjoint_sdiff
  rwa [Finset.union_sdiff_of_subset h] at hh

def patch (x : Finset (Surf d)) (z : Surf d) (r : ℝ) := x.filter fun i => dist z i < r

lemma patch_size (x : Finset (Surf d)) (z : Surf d) (r : ℝ) :
    num x z r false = (patch x z r).card := by
  rw [num_card]
  simp [patch,hit]

lemma patch_sub (x : Finset (Surf d)) (z : Surf d) (r : ℝ) : patch x z r ⊆ x :=
  Finset.filter_subset _ _

lemma patch_in (x : Finset (Surf d)) (z : Surf d) (r : ℝ) : inside (patch x z r) z r :=
  fun _ hi => (Finset.mem_filter.mp hi).2.le

lemma patch_out (hi : inside A z (r-b)) :
    Far A (x \ patch x z r) b := by
  intro i hii j hj
  obtain ⟨hj,hj'⟩ := Finset.mem_sdiff.mp hj
  have h : r ≤ dist z j := le_of_not_gt fun h => hj' (Finset.mem_filter.mpr ⟨hj,h⟩)
  linarith [hi i hii,dist_triangle z i j]

lemma far_in (hi : inside A z r) (hj : inside B y R) (h : b+r+R ≤ dist z y) :
    Far A B b := by
  intro i hii j hjj
  linarith [hi i hii,hj j hjj,dist_triangle z i y,dist_triangle i j y,dist_comm j y]

def Gain (s a g : ℝ) (x : Finset (Surf d)) := ∀ Y : Finset (Surf d), x.card ≤ Y.card →
    E s a x + g*((Y.card:ℝ)-x.card) ≤ E s a Y

lemma comparison (p : Bounds d) (hs : (d:ℝ) < s) (hx : Good s c a x)
    (hU : 1 ≤ U) (he : p.H s * U^((d:ℝ)-s) < e) (hg : Gain s a g x)
    (hB : B ⊆ x) (hDB : B.card ≤ D.card) (hf : Far D (x \ B) (U*a)) :
    E s a B + g*((D.card:ℝ)-B.card) ≤ E s a D + 2*(D.card:ℝ)*e := by
  obtain ⟨h1,h2⟩ := join_bound p hs hx.pos hx.small hU he
    (hx.apart.sub (show x \ B ⊆ x from Finset.sdiff_subset)) hf
  have h3 := Finset.card_sdiff_add_card_eq_card hB
  have h4 := hg (D ∪ (x \ B)) (by omega)
  have h5 : (((D ∪ (x \ B)).card:ℝ)-x.card) = (D.card:ℝ)-B.card := by
    rw [h1,← h3,Nat.cast_add,Nat.cast_add]
    ring
  rw [h5] at h4
  linarith only [h4,h2,remove_bound s hx.pos hB]

set_option maxHeartbeats 900000 in
lemma swap_bound (p : Bounds d) (hs : (d:ℝ) < s) (hx : Good s c a x)
    (hU : 1 ≤ U) (he : p.H s * U^((d:ℝ)-s) < e)
    (hA : A ⊆ x) (hB : B ⊆ x) (hd : Disjoint A B)
    {F : Finset (Surf d)} (hD : D.card = A.card) (hF : F.card = B.card)
    (hsep : sep D a) (hf : Far F D (U*a))
    (hfd : Far D (x \ B) (U*a)) (hff : Far F (x \ A) (U*a)) :
    E s a A + E s a B ≤ E s a D + E s a F + 2*(B.card:ℝ)*e + 2*((B.card:ℝ)+(A.card:ℝ))*e := by
  let Z := x \ (A ∪ B)
  have hz : Z ⊆ x := Finset.sdiff_subset
  have hfar : Far (F ∪ D) Z (U*a) := by
    intro i hi j hj
    obtain ⟨hj,hj'⟩ := Finset.mem_sdiff.mp hj
    rcases Finset.mem_union.mp hi with h|h
    · exact hff i h j (Finset.mem_sdiff.mpr ⟨hj,fun m => hj' (Finset.mem_union_left B m)⟩)
    · exact hfd i h j (Finset.mem_sdiff.mpr ⟨hj,fun m => hj' (Finset.mem_union_right A m)⟩)
  obtain ⟨h1,h2⟩ := join_bound p hs hx.pos hx.small hU he hsep hf
  obtain ⟨h3,h4⟩ := join_bound p hs hx.pos hx.small hU he (hx.apart.sub hz) hfar
  have hab := Finset.union_subset hA hB
  have h5 : Z.card + (A.card+B.card) = x.card := by
    rw [← Finset.card_union_of_disjoint hd]
    exact Finset.card_sdiff_add_card_eq_card hab
  rw [h1,hD,hF] at h3
  have h6 := hx.best a hx.pos ((F ∪ D) ∪ Z) (by omega)
  rw [h1,hF,hD,Nat.cast_add] at h4
  rw [hF] at h2
  have h7 : E s a (A ∪ B) + E s a Z ≤ E s a x := remove_bound _ hx.pos hab
  linarith only [h2,h4,h6,h7,E_le_union s hx.pos hd]

-- A and B are the two cap energies. D is a dilated copy of A and F a compressed
-- copy of B. Combine the competitor using D alone with the one using both copies.
-- Multiplying the first bound by q-1 cancels the leading energies in the second.
set_option maxHeartbeats 800000 in
lemma balance {q H δ : ℝ} (hq : 1 < q) (hg : 0 < g) (hδ : 0 < δ) :
    ∃ e : ℝ, 0 < e ∧ ∀ X Y A B D F : ℝ, 0 ≤ X → Y ≤ X →
    A ≤ X*H → B ≤ Y*H → 0 < H →
    D ≤ (q⁻¹+e)*A → F ≤ (q+e)*B →
    B + g*(X-Y) ≤ D + 2*X*e →
    A+B ≤ D+F+2*Y*e+2*(Y+X)*e → X-Y ≤ δ*X := by
  have hq' := sub_pos.mpr hq
  obtain ⟨e,he,_,he'⟩ := choose_small
    (F := fun t => (2*H+6+(q-1)*(H+2))*t) (B := (q-1)*g*δ)
    (by fun_prop) (by rw [mul_zero]; positivity)
  refine ⟨e,he,fun X Y A B D F hX hYX hA hB hH hD hF hc hs => ?_⟩
  have h1 : B + g*(X-Y) ≤ q⁻¹*A + (H+2)*X*e := by
    linarith only [hc,hD,mul_le_mul_of_nonneg_right hA he.le]
  have h2 : A+B ≤ q⁻¹*A + q*B + (2*H+6)*X*e := by
    have hB' := hB.trans (mul_le_mul_of_nonneg_right hYX hH.le)
    linarith only [hs,hD,hF,mul_le_mul_of_nonneg_right hA he.le,
      mul_le_mul_of_nonneg_right hB' he.le,mul_le_mul_of_nonneg_right hYX he.le]
  have h3 : q*q⁻¹*A = A := by rw [mul_inv_cancel₀ (by linarith : q ≠ 0),one_mul]
  apply le_of_mul_le_mul_left _ (mul_pos hq' hg)
  linarith only [h2,mul_le_mul_of_nonneg_left h1 hq'.le,h3,
    mul_le_mul_of_nonneg_right he'.le hX]


-- The copies stay a distance U*a from the retained points. This makes each
-- cross interaction sum small, even if the two original populations differ.
set_option maxHeartbeats 1400000 in
lemma exchange (p : Bounds d) (hs : (d:ℝ) < s) (hc : 0 < c) (hk : 1 < k)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ b T : ℝ, 0 < b ∧ b ≤ 2 ∧ 1 ≤ T ∧
    ∀ {a : ℝ} {x : Finset (Surf d)}, Good s c a x → ∀ z y : Surf d,
      1/2 ≤ dist z y → ∀ r : ℝ, T*a ≤ r → r ≤ b →
      num x z r false - num x y (k*r) false ≤ δ*num x z r false := by
  have hk' := zero_lt_one.trans hk
  have hs' := spow hs
  obtain ⟨g,hg,hgain⟩ := penalty p hs hc
  obtain ⟨e,he,halg⟩ := balance (H := p.H s) (Real.one_lt_rpow hk hs') hg hδ
  obtain ⟨U,hU,hU'⟩ := small_tail p hs he
  obtain ⟨b,u,hb,hu,hup⟩ := copy d hs' hk' he
  obtain ⟨b',v,hb',hv,hdn⟩ := copy d hs' (inv_pos.mpr hk') he
  have hvk := mul_pos hv hk'
  let T := max U (max (U/u) (U/(v*k)))
  have hT : U ≤ T := le_max_left _ _
  refine ⟨min (min b (b'/k)) (min 2 (1/(6*k))),T,by positivity,
    (min_le_right _ _).trans (min_le_left _ _),hU.trans hT,?_⟩
  intro a x hx z y hzy r hr hrb
  have ha := hx.pos
  have ht := (mul_le_mul_of_nonneg_right hT ha.le).trans hr
  have hta := (le_mul_of_one_le_left ha.le hU).trans ht
  have hr' := ha.trans_le hta
  have hkr := mul_pos hk' hr'
  have hrk := le_mul_of_one_le_left hr'.le hk.le
  have hru : U*a ≤ u*r := by
    have h : U/u ≤ T := (le_max_left _ _).trans (le_max_right _ _)
    have hh := (mul_le_mul_of_nonneg_right h ha.le).trans hr
    rwa [div_mul_eq_mul_div,div_le_iff₀ hu,mul_comm r u] at hh
  have hrv : U*a ≤ v*(k*r) := by
    have h : U/(v*k) ≤ T := (le_max_right _ _).trans (le_max_right _ _)
    have hh := (mul_le_mul_of_nonneg_right h ha.le).trans hr
    rwa [div_mul_eq_mul_div,div_le_iff₀ hvk,mul_comm r (v*k),mul_assoc] at hh
  obtain ⟨⟨hrb,hrb'⟩,_,hr6⟩ := (and_congr le_min_iff le_min_iff).mp (le_min_iff.mp hrb)
  rw [le_div_iff₀ hk',mul_comm] at hrb'
  rw [le_div_iff₀ (by positivity)] at hr6
  have hfar : U*a+r+k*r ≤ dist z y := by
    linarith only [hzy,hr6,hrk,ht]
  let A := patch x z r
  let B := patch x y (k*r)
  have hA : A ⊆ x := patch_sub x z r
  have hB : B ⊆ x := patch_sub x y (k*r)
  have hi : inside A z r := patch_in x z r
  have hj : inside B y (k*r) := patch_in x y (k*r)
  rw [patch_size,patch_size]
  change (A.card:ℝ)-B.card ≤ δ*A.card
  rcases le_total B.card A.card with hBA|hBA
  case inr =>
    exact (sub_nonpos.mpr (Nat.cast_le.mpr hBA)).trans (by positivity)
  have hu' := zero_lt_one.trans_le hU
  have hd : Disjoint A B := Finset.disjoint_left.mpr fun i h1 h2 => by
    have h := far_in hi hj hfar i h1 i h2
    rw [dist_self] at h
    exact (mul_pos hu' ha).not_ge h
  obtain ⟨D,hD,hiD,hED,hsep⟩ := hup a r ha hr' hrb z y A hi
  obtain ⟨F,hF,hiF,hEF,_⟩ := hdn a (k*r) ha hkr hrb' y z B hj
  rw [inv_mul_cancel_left₀ hk'.ne'] at hiF
  have hdi : inside D y (k*r-U*a) := fun i h => (hiD i h).trans (by linarith)
  have hfi : inside F z (r-U*a) := fun i h => (hiF i h).trans (by linarith)
  have hfd : Far F D (U*a) :=
    far_in hfi hdi (by linarith only [hfar,mul_pos hu' ha])
  have hfd' : Far D (x \ B) (U*a) := patch_out hdi
  have hff' : Far F (x \ A) (U*a) := patch_out hfi
  have hcopy := comparison p hs hx hU hU' (show Gain s a g x from hgain hx) hB
    (hBA.trans_eq hD.symm) hfd'
  rw [hD] at hcopy
  have hswap := swap_bound p hs hx hU hU' hA hB hd hD hF
    (hsep hk (hx.apart.sub hA)) hfd hfd' hff'
  rw [Real.rpow_neg hk'.le] at hED
  rw [Real.inv_rpow hk'.le,Real.rpow_neg hk'.le,inv_inv] at hEF
  exact halg _ _ _ _ _ _ (Nat.cast_nonneg _) (Nat.cast_le.mpr hBA)
    (E_bound p hs ha hx.small (hx.apart.sub hA)) (E_bound p hs ha hx.small (hx.apart.sub hB))
    (p.Hp hs) hED hEF hcopy hswap

lemma grow (p : Bounds d) (hb : 0 < b) (hbr : b ≤ r) (hr : r ≤ 2)
    (hL : 0 ≤ L) (h : crowd x b L) (y : Surf d) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    num x y ((1+t)*r) false - num x y r false ≤ K d*L*(t*r+b)*r^(d-1) := by
  have hp := hb.trans_le hbr
  have htr := mul_nonneg ht hp.le
  unfold num
  rw [← Finset.sum_sub_distrib]
  refine (le_abs_self _).trans ?_
  apply le_trans _ (border_le p hb hbr hr hL h y htr (mul_le_of_le_one_left hp.le ht1))
  rw [← mul_one ((border x y r (t*r)).card:ℝ)]
  apply bd_sum
  · intro i
    split_ifs <;> norm_num
  · intro i hi
    simp only [hit,Bool.false_eq_true,↓reduceIte]
    rcases lt_abs.mp hi with h1|h1
    · rw [ite_eq_right (by linarith),ite_eq_right (by linarith),sub_self]
    · rw [ite_eq_left (by linarith),ite_eq_left (by linarith),sub_self]

lemma antipode (z : Surf d) : ∃ w : Surf d, dist z w = 2 := by
  let w : Surf d := ⟨-z.val,by rw [mem_sphere,dist_zero_right,norm_neg,norm_eq_of_mem_sphere]⟩
  refine ⟨w,?_⟩
  rw [Subtype.dist_eq,dist_eq_norm,show w.val = -z.val from rfl,sub_neg_eq_add,
    ← two_smul ℝ,norm_smul,norm_eq_of_mem_sphere]
  norm_num

def intensity (p : Bounds d) (c : ℝ) (x : Finset (Surf d)) :=
  (x.card:ℝ)/(c^d*p.l)

set_option maxHeartbeats 900000 in
lemma oscillation (p : Bounds d) (hs : (d:ℝ) < s) (hc : 0 < c)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ b T : ℝ, 0 < b ∧ b ≤ 2 ∧ 1 ≤ T ∧
    ∀ {a : ℝ} {x : Finset (Surf d)}, Good s c a x → ∀ r : ℝ, T*a ≤ r → r ≤ b →
      ∀ z y, num x z r false - num x y r false ≤ 8*δ*K d*intensity p c x*r^d := by
  obtain ⟨b,T,hb,hb2,hT,hex⟩ := exchange p hs hc (lt_add_of_pos_right 1 hδ) hδ
  refine ⟨b,max T δ⁻¹,hb,hb2,hT.trans (le_max_left _ _),?_⟩
  intro a x hx r hr hrb
  have ha := hx.pos
  have hta := (mul_le_mul_of_nonneg_right (le_max_left T δ⁻¹) ha.le).trans hr
  have har := (le_mul_of_one_le_left ha.le hT).trans hta
  have h1 := (mul_le_mul_of_nonneg_right (le_max_right T δ⁻¹) ha.le).trans hr
  rw [← div_eq_inv_mul,div_le_iff₀ hδ] at h1
  have hr' := ha.trans_le har
  have hr2 := hrb.trans hb2
  have hl := p.pos
  have hk := Kp p.dim
  let L := intensity p c x
  have hL : 0 ≤ L := by unfold L intensity; positivity
  have hC : crowd x a L := hx.crowded p hc
  have hfar (z y : Surf d) (hzy : 1/2 ≤ dist z y) :
      num x z r false - num x y r false ≤ 4*δ*K d*L*r^d := by
    have h2 := hex hx z y hzy r hta hrb
    have h3 := grow p ha har hr2 hL hC y hδ.le hδ1
    have h4 := bulk p ha har hr2 hL hC z false
    have hd : r*r^(d-1) = r^d := by
      rw [← pow_succ',show d-1+1 = d by have := p.dim; omega]
    have h5 : K d*L*(δ*r+a)*r^(d-1) ≤ 2*δ*K d*L*r^d := by
      calc
        _ ≤ K d*L*(δ*r+δ*r)*r^(d-1) := by gcongr; linarith
        _ = _ := by rw [← hd]; ring
    linarith only [h2,h3,mul_le_mul_of_nonneg_left h4 hδ.le,h5]
  intro z y
  change _ ≤ 8*δ*K d*L*r^d
  rcases le_or_gt (1/2:ℝ) (dist z y) with h|h
  · exact (hfar z y h).trans (by gcongr; norm_num)
  obtain ⟨w,hw⟩ := antipode z
  have hwy : 1/2 ≤ dist w y := by linarith [dist_triangle z y w,dist_comm w y]
  linarith only [hfar z w (by linarith),hfar w y hwy]


lemma avg_err (x : Finset (Surf d)) (t : ℝ) (S : Set (Surf d))
    {m e : ℝ} (h : ∀ y, |num x y t false - m| ≤ e) :
    |(∫ y in S, num x y t false ∂surf d) - (surf d).real S * m| ≤ e*(surf d).real S := by
  have hb := norm_setIntegral_le_of_norm_le_const (μ := surf d)
    (f := fun y => num x y t false - m) (C := e) (s := S) (by finiteness)
    (fun y _ => by rw [Real.norm_eq_abs]; exact h y)
  rw [integral_sub (num_int x t).integrableOn (integrable_const _),
    setIntegral_const,smul_eq_mul,Real.norm_eq_abs] at hb
  exact hb

lemma mean_num (p : Bounds d) (x : Finset (Surf d)) (ht : 0 < t) (ht2 : t ≤ 2)
    (h : ∀ z y, num x z t false - num x y t false ≤ e) (z : Surf d) :
    |num x z t false - (x.card:ℝ)/vol d 2 * vol d t| ≤ e := by
  have hv := p.vp (show (0:ℝ) < 2 by norm_num) le_rfl
  have ha := avg_err x t univ (m := num x z t false) (e := e)
    (fun y => abs_sub_le_iff.mpr ⟨h y z,h z y⟩)
  have hi : (∫ y in (univ : Set (Surf d)), num x y t false ∂surf d) = x.card*vol d t := by
    have h0 : (∫ y in (univ : Set (Surf d)), num x y t false ∂surf d) =
        ∑ i ∈ x, (surf d).real (ball i t ∩ univ) := by
      rw [← sum_balls]
      apply setIntegral_congr_fun MeasurableSet.univ
      intro y _
      simp [num,hit,indicator,mem_ball]
    rw [h0]
    simp only [inter_univ,show ∀ i : Surf d, (surf d).real (ball i t) = vol d t from
      fun i => cap p.dim i ⟨ht.le,ht2⟩, Finset.sum_const,nsmul_eq_mul]
  rw [hi,cap_full p.dim,abs_sub_comm] at ha
  apply le_of_mul_le_mul_right _ hv
  rw [show ∀ u : ℝ, |u| * vol d 2 = |u*vol d 2| from fun u => by rw [abs_mul,abs_of_pos hv]]
  rw [show (num x z t false - (x.card:ℝ)/vol d 2*vol d t)*vol d 2 =
      vol d 2*num x z t false - x.card*vol d t by
      rw [sub_mul,mul_right_comm ((x.card:ℝ)/vol d 2),div_mul_cancel₀ _ hv.ne',mul_comm (num x z t false)]]
  exact ha

-- Average counts of radius t inside the requested cap. Only a boundary strip
-- can affect the comparison, including points exactly on the boundary.
set_option maxHeartbeats 1100000 in
lemma from_osc (p : Bounds d) (ha : 0 < a) (hL : 0 ≤ L) (hc : crowd x a L)
    {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hat : a ≤ t) (htr : t ≤ δ*R) (hR : R ≤ 2)
    (hε : 10*δ*K d*L/p.l ≤ ε*((x.card:ℝ)/vol d 2))
    (h : ∀ z y, num x z t false - num x y t false ≤ 8*δ*K d*L*t^d)
    (z : Surf d) (cl : Bool) :
    |num x z R cl - x.card*area d R/area d 2| ≤ ε*(x.card*area d R/area d 2) := by
  have ht := ha.trans_le hat
  have hr := pos_of_mul_pos_right (ht.trans_le htr) hδ.le
  have htR := htr.trans (mul_le_of_le_one_left hr.le hδ1)
  have hv := p.vp ht (htR.trans hR)
  have hw := p.vp hr hR
  have hl := p.pos
  have hk := Kp p.dim
  let M := (x.card:ℝ)/vol d 2
  have h1 : |avgNum x z R t - vol d R*(M*vol d t)| ≤ (8*δ*K d*L*t^d)*vol d R := by
    unfold avgNum
    rw [show vol d R = (surf d).real (ball z R) from (cap p.dim z ⟨hr.le,hR⟩).symm]
    exact avg_err _ _ _ (mean_num p x ht (htR.trans hR) h)
  have h2 := smooth p ha (hat.trans htR) hR hL hc z ht htR cl
  have hb : K d*L*(t+a)*R^(d-1) ≤ (2*δ*K d*L/p.l)*vol d R := by
    calc
      _ ≤ K d*L*(2*δ*R)*R^(d-1) := by gcongr; linarith
      _ = (2*δ*K d*L/p.l)*(p.l*R^d) := by
        have he : R*R^(d-1) = R^d := by
          rw [← pow_succ',show d-1+1 = d by have := p.dim; omega]
        rw [← he]
        rw [div_mul_eq_mul_div,eq_div_iff hl.ne']
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (p.low R ⟨hr.le,hR⟩) (by positivity)
  have ht' : 8*δ*K d*L*t^d ≤ (8*δ*K d*L/p.l)*vol d t := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (p.low t ⟨ht.le,htR.trans hR⟩)
      (show 0 ≤ 8*δ*K d*L/p.l by positivity))
    exact le_of_eq (by field_simp)
  have he : x.card*area d R/area d 2 = M * vol d R := by
    have hf := fac_pos p.dim
    have hv2 := p.vp (show (0:ℝ) < 2 by norm_num) le_rfl
    have ha2 : 0 < area d 2 := pos_of_mul_pos_right hv2 hf.le
    unfold M vol
    field_simp
  rw [he]
  apply le_of_mul_le_mul_left _ hv
  calc
    _ = |vol d t*num x z R cl - vol d R*(M*vol d t)| := by
      rw [show ∀ u : ℝ, vol d t*|u| = |vol d t*u| from fun u => by rw [abs_mul,abs_of_pos hv]]
      congr 1
      ring
    _ ≤ |avgNum x z R t - vol d t*num x z R cl| +
        |avgNum x z R t - vol d R*(M*vol d t)| := by
      rw [abs_sub_comm (avgNum x z R t) (vol d t*_)]
      exact abs_sub_le .. 
    _ ≤ (2*δ*K d*L/p.l)*vol d R*vol d t + (8*δ*K d*L/p.l)*vol d t*vol d R :=
      (add_le_add (h2.trans (mul_le_mul_of_nonneg_right hb hv.le))
        (h1.trans (mul_le_mul_of_nonneg_right ht' hw.le)))
    _ = (10*δ*K d*L/p.l)*(vol d R*vol d t) := by ring
    _ ≤ (ε*M)*(vol d R*vol d t) := mul_le_mul_of_nonneg_right hε (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 900000 in
lemma windows (p : Bounds d) (hs : (d:ℝ) < s) (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {a : ℝ} {x : Finset (Surf d)}, Good s c a x →
      ∀ (z : Surf d) (R : ℝ) (cl : Bool), T*a ≤ R → R ≤ 2 →
      |num x z R cl - x.card*area d R/area d 2| ≤ ε*(x.card*area d R/area d 2) := by
  have hl := p.pos
  have hk := Kp p.dim
  have hv := p.vp (show (0:ℝ) < 2 by norm_num) le_rfl
  obtain ⟨δ,hδ,hδ1,hδ'⟩ := choose_small (F := fun t => 10*t*K d*vol d 2)
    (B := ε*(c^d*p.l)*p.l) (by fun_prop) (by simp only [mul_zero,zero_mul]; positivity)
  obtain ⟨b,T,hb,_,hT,h⟩ := oscillation p hs hc hδ hδ1
  let Q := max (T/δ) (2*T/b)
  have hq : 1 ≤ Q := (one_le_div hδ |>.mpr (hδ1.trans hT)).trans (le_max_left _ _)
  refine ⟨Q,hq,?_⟩
  intro a x hx z R cl hr hr2
  have ha := hx.pos
  have htr : T*a ≤ δ*R := by
    have h1 := (mul_le_mul_of_nonneg_right (le_max_left (T/δ) (2*T/b)) ha.le).trans hr
    rwa [div_mul_eq_mul_div,div_le_iff₀ hδ,mul_comm R δ] at h1
  have htb : T*a ≤ b := by
    have h1 := (mul_le_mul_of_nonneg_right (le_max_right (T/δ) (2*T/b)) ha.le).trans
      (hr.trans hr2)
    rw [div_mul_eq_mul_div,div_le_iff₀ hb] at h1
    linarith
  have hL : 0 ≤ intensity p c x := by unfold intensity; positivity
  refine from_osc p ha hL (hx.crowded p hc) hδ hδ1 (le_mul_of_one_le_left ha.le hT)
    htr hr2 ?_ (h hx _ le_rfl htb) z cl
  unfold intensity
  rw [← mul_div_assoc,div_div,← mul_div_assoc ε,div_le_div_iff₀ (by positivity) hv]
  linarith only [mul_le_mul_of_nonneg_right hδ'.le (Nat.cast_nonneg (α := ℝ) x.card)]


def points (y : Fin N → Surf d) := Finset.univ.image y

lemma points_card {y : Fin N → Surf d} (hy : Function.Injective y) :
    (points y).card = N := by
  rw [points,Finset.card_image_of_injective _ hy,Finset.card_univ,Fintype.card_fin]

lemma enum (x : Finset (Surf d)) (h : x.card = N) :
    ∃ y : Fin N → Surf d, Function.Injective y ∧ points y = x := by
  let e := (Finset.equivFinOfCardEq h).symm
  refine ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact (e i).property
  · intro hz
    exact Finset.mem_image.mpr ⟨e.symm ⟨z,hz⟩,Finset.mem_univ _,by simp⟩

def rawEnergy (s : ℝ) (x : Fin N → Raw d) :=
  let kernel := fun r : ℝ =>
    if 0 < s then r^(-s) else if s = 0 then -Real.log r else -(r^(-s))
  ∑ i, ∑ j, if i = j then (0:ℝ) else kernel (chord (x i) (x j))

def adm (s : ℝ) (x : Fin N → Raw d) := (∀ i, ∑ k, (x i k)^2 = 1) ∧
  (0 ≤ s → Function.Injective x)
def Opt (s : ℝ) (x : Fin N → Raw d) :=
  adm s x ∧ ∀ y : Fin N → Raw d, adm s y → rawEnergy s x ≤ rawEnergy s y

lemma energy_points (hs : 0 < s) (ha : 0 < a) {y : Fin N → Surf d}
    (hy : Function.Injective y) :
    E s a (points y) = rawEnergy s (fun i => coords (y i)) / a^(-s) := by
  simp only [E,points,rawEnergy,ite_eq_left hs]
  rw [Finset.sum_image hy.injOn,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [row,Finset.sum_image hy.injOn,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [h,w0 hs]
  rw [ite_eq_right h,← dist_chord,w,Real.div_rpow dist_nonneg ha.le]

lemma prepare (hs : 0 < s) {x : Fin N → Raw d} (hx : Opt s x) :
    ∃ y : Fin N → Surf d, Function.Injective y ∧
      (∀ i, coords (y i) = x i) ∧ Best s (points y) := by
  let y := fun i => liftPt (d := d) (x i) (hx.1.1 i)
  have he (i : Fin N) : coords (y i) = x i := coords_lift _ _
  have hy : Function.Injective y := by
    intro i j hij
    exact hx.1.2 hs.le ((he i).symm.trans ((congrArg coords hij).trans (he j)))
  refine ⟨y,hy,he,fun a ha Y hY => ?_⟩
  obtain ⟨v,hv,rfl⟩ := enum Y (hY.trans (points_card hy))
  rw [energy_points hs ha hy,energy_points hs ha hv,
    show (fun i => coords (y i)) = x from funext he]
  exact div_le_div_of_nonneg_right (hx.2 (fun i => coords (v i))
    ⟨fun i => coords_unit (v i),fun _ => (coords_inj d).comp hv⟩) (by positivity)

def count (x : Fin N → Raw d) (z : Raw d) (r : ℝ) (cl : Bool) : ℝ :=
  ((Finset.univ.filter fun i => if cl then chord z (x i) ≤ r else chord z (x i) < r).card:ℝ)

lemma transfer {x : Fin N → Raw d} {y : Fin N → Surf d} (hy : Function.Injective y)
    (he : ∀ i, coords (y i) = x i) (z : Raw d) (hz : ∑ k, (z k)^2 = 1) (r : ℝ) (cl : Bool) :
    num (points y) (liftPt z hz) r cl = count x z r cl := by
  rw [num,points,Finset.sum_image hy.injOn]
  simp only [dist_chord,coords_lift,he,hit,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,mul_one,count]

lemma count_all (p : Bounds d) (hs : (d:ℝ) < s) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ N, 2 ≤ N → ∀ x : Fin N → Raw d, Opt s x →
    ∀ (z : Raw d) (r : ℝ) (cl : Bool), (∑ k, (z k)^2 = 1) →
      T*spacing d N ≤ r → r ≤ 2 →
      |count x z r cl - N*area d r/area d 2| ≤ ε*(N*area d r/area d 2) := by
  obtain ⟨c,hc,hc1,hsep⟩ := separated p hs
  obtain ⟨T,hT,hwin⟩ := windows p hs hc hε
  refine ⟨T,hT,?_⟩
  intro N hn x hx z r cl hz hr hr2
  obtain ⟨y,hy,he,hb⟩ := prepare (spow hs) hx
  have hcard := points_card hy
  obtain ⟨hh,hh1,_⟩ := sp p.dim hn
  have hn' : 2 ≤ (points y).card := hn.trans_eq hcard.symm
  have hcs := mul_le_of_le_one_left hh.le hc1
  have hg : Good s c (c*spacing d N) (points y) := by
    refine ⟨hn',hb,mul_pos hc hh,hcs.trans (by linarith),?_,?_⟩
    · simpa only [hcard] using hsep (points y) hn' hb
    · rw [hcard,mass p.dim hn]
  have h := hwin hg (liftPt z hz) r cl
    ((mul_le_mul_of_nonneg_left hcs (zero_le_one.trans hT)).trans hr) hr2
  rwa [transfer hy he,hcard] at h

lemma cover (p : Bounds d) (hs : (d:ℝ) < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ N, 2 ≤ N → ∀ x : Fin N → Raw d, Opt s x →
    ∀ z : Raw d, (∑ k, (z k)^2 = 1) → ∃ i, chord z (x i) ≤ C*spacing d N := by
  obtain ⟨C,hC,hw⟩ := count_all p hs (show (0:ℝ) < 1/2 by norm_num)
  have hc := zero_lt_one.trans_le hC
  refine ⟨C,hc,?_⟩
  intro N hn x hx z hz
  let r := C*spacing d N
  have hr : 0 < r := mul_pos hc (sp p.dim hn).1
  rcases le_or_gt r 2 with h|h
  · by_contra! hnone
    have hz0 : count x z r true = 0 := by
      have hne : ∀ i, ¬chord z (x i) ≤ r := fun i => (hnone i).not_ge
      simp [count,hne]
    have ht := hw N hn x hx z r true hz le_rfl h
    have hf := fac_pos p.dim
    have hp : 0 < area d r := pos_of_mul_pos_right (p.vp hr h) hf.le
    have h2 : 0 < area d 2 := pos_of_mul_pos_right
      (p.vp (show (0:ℝ) < 2 by norm_num) le_rfl) hf.le
    have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have he : 0 < N*area d r/area d 2 := by positivity
    rw [hz0,zero_sub,abs_neg,abs_of_pos he] at ht
    linarith
  · let i : Fin N := ⟨0,by omega⟩
    have ht := diameter (liftPt z hz) (liftPt (d := d) (x i) (hx.1.1 i))
    rw [dist_chord,coords_lift,coords_lift] at ht
    exact ⟨i,ht.trans h.le⟩

end Super

open Super

set_option maxHeartbeats 1000000 in
theorem Conjectures.EdgePublic.GeoSupercriticalWindows : (by
  classical
  exact (∀ d : ℕ, 2 ≤ d → ∀ s : ℝ, (d:ℝ) < s →
let X := Fin (d+1) → ℝ
let sphere := fun x : X => ∑ i, (x i)^2 = 1
let chord := fun x y : X => Real.sqrt (∑ i, (x i-y i)^2)
let kernel := fun r : ℝ =>
 if 0 < s then r^(-s) else if s = 0 then -Real.log r else -(r^(-s))
let h := fun N : ℕ => (N:ℝ)^(-(1:ℝ)/d)
let admissible := fun (N : ℕ) (x : Fin N → X) =>
 (∀ i, sphere (x i)) ∧ (0 ≤ s → Function.Injective x)
let cost := fun (N : ℕ) (x : Fin N → X) =>
 ∑ i, ∑ j, if i = j then (0:ℝ) else kernel (chord (x i) (x j))
let best := fun (N : ℕ) (x : Fin N → X) =>
 admissible N x ∧ ∀ y, admissible N y → cost N x ≤ cost N y

let A := fun r : ℝ => ∫ t in (0:ℝ)..r, t^(d-1)*(1-t^2/4)^(((d:ℝ)-2)/2)
let cnt := fun (N : ℕ) (x : Fin N → X) z r (closed : Bool) =>
 ((Finset.univ.filter (fun i => if closed then chord z (x i) ≤ r else chord z (x i) < r)).card:ℝ)
let expected := fun (N : ℕ) (r : ℝ) => (N:ℝ)*A r/A 2
(∃ c C : ℝ, 0 < c ∧ 0 < C ∧ 
∀ (N : ℕ), 2 ≤ N → ∀ x, best N x →

(∀ i j, i ≠ j → c*h N ≤ chord (x i) (x j)) ∧
(∀ z, sphere z → ∃ i, chord z (x i) ≤ C*h N)
) ∧
∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 1 ≤ T ∧

∀ (N : ℕ), 2 ≤ N → ∀ x, best N x →

∀ z r closed, sphere z → T*h N ≤ r → r ≤ 2 →
 |cnt N x z r closed-expected N r| ≤ ε*expected N r)) := by
  classical
  intro d hd s hs
  dsimp only
  obtain ⟨p⟩ := bounds hd
  obtain ⟨c,hc,_,hsep⟩ := separated p hs
  obtain ⟨C,hC,hcover⟩ := Super.cover p hs
  refine ⟨⟨c,C,hc,hC,?_⟩,fun ε hε => count_all p hs hε⟩
  intro N hn x hx
  refine ⟨?_,hcover N hn x hx⟩
  obtain ⟨y,hy,he,hb⟩ := prepare (d := d) (spow hs) (show Opt s x from hx)
  have hcard := points_card hy
  have ha := hsep (points y) (hn.trans_eq hcard.symm) hb
  rw [hcard] at ha
  intro i j hij
  have hm (i : Fin N) : y i ∈ points y := Finset.mem_image_of_mem y (Finset.mem_univ i)
  have h := ha (y i) (hm i) (y j) (hm j) (hy.ne hij)
  rw [dist_chord,he,he] at h
  exact (le_mul_of_one_le_left (mul_pos hc (sp hd hn).1).le
    (by norm_num : (1:ℝ) ≤ 2)).trans h
