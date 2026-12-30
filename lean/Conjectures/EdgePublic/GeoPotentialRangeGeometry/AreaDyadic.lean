import Conjectures.EdgePublic.GeoPotentialRangeGeometry.Base

/-!
Spherical probability and cap estimates. Normalize volume on the open unit ball,
then project away from its center. At the north pole each cap pulls back to a
cone between two boxes with d sides proportional to the chord radius.
-/

noncomputable section

open Finset MeasureTheory Metric

namespace PotentialRange
namespace Area

variable {d : ℕ}

private abbrev W (m : ℕ) := EuclideanSpace ℝ (Fin (m+1))

private def base (m : ℕ) := ball (0 : W m) 1

private theorem base_pos : volume (base d) ≠ 0 :=
  (Metric.measure_ball_pos volume _ zero_lt_one).ne'

private def normalized (m : ℕ) : Measure (W m) :=
  (volume (base m))⁻¹ • volume.restrict (base m)

private def direction (v : W d) : Point d := WithLp.ofLp (‖v‖⁻¹ • v)

private theorem direction_meas : Measurable (direction (d := d)) :=
  (PiLp.volume_preserving_ofLp (Fin (d+1))).measurable.comp
    (show Measurable (fun v : W d => ‖v‖⁻¹ • v) by fun_prop)

private theorem chord_meas (z : Point d) : Measurable (fun x => chord z x) := by
  unfold chord
  fun_prop

private theorem sphere_norm (x : Point d) :
    sphere x ↔ ‖(WithLp.toLp 2 x : W d)‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

private theorem direction_sphere {v : W d} (hv : v ≠ 0) : sphere (direction v) := by
  rw [sphere_norm]
  change ‖‖v‖⁻¹ • v‖ ^ 2 = 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv), one_pow]

private theorem invariant (R : W d ≃ₗᵢ[ℝ] W d) : (normalized d).map R = normalized d := by
  ext A hA
  have hB : R ⁻¹' base d = base d := by
    ext v
    simp only [Set.mem_preimage, base, mem_ball_zero_iff, R.norm_map]
  have hb : MeasurableSet (base d) := measurableSet_ball
  have hx := R.measurePreserving.measure_preimage (hA.inter hb).nullMeasurableSet
  rw [Set.preimage_inter, hB] at hx
  rw [Measure.map_apply R.continuous.measurable hA, normalized, smul_apply,
    smul_apply, Measure.restrict_apply (hA.preimage R.continuous.measurable),
    Measure.restrict_apply hA, hx]

end Area

open Area

/-- The law of the direction of a uniform point in the open unit ball. -/
def area (d : ℕ) : Measure (Point d) := (normalized d).map direction

instance area_probability (d : ℕ) : IsProbabilityMeasure (area d) := by
  constructor
  rw [area, Measure.map_apply direction_meas MeasurableSet.univ, Set.preimage_univ,
    normalized, smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel base_pos measure_ball_ne_top]

theorem ae_sphere {d : ℕ} : ∀ᵐ x ∂area d, sphere x := by
  have hs : MeasurableSet {x : Point d | sphere x} := by
    unfold sphere
    exact (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
  rw [area, ae_map_iff direction_meas.aemeasurable hs, normalized]
  apply Measure.ae_smul_measure
  apply ae_restrict_of_ae
  exact (volume.ae_ne 0).mono fun _ hv => direction_sphere hv

theorem area_radial {d : ℕ} (_hd : 2 ≤ d) {z w : Point d} (hz : sphere z) (hw : sphere w) :
    (area d).map (fun x => chord z x) = (area d).map (fun x => chord w x) := by
  have hn : ‖(WithLp.toLp 2 z : W d)‖ = ‖(WithLp.toLp 2 w : W d)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact ((sphere_norm _).mp hz).trans ((sphere_norm _).mp hw).symm
  obtain ⟨R, hR⟩ : ∃ R : W d ≃ₗᵢ[ℝ] W d, R (WithLp.toLp 2 z) = WithLp.toLp 2 w :=
    ⟨_, Submodule.reflection_sub hn⟩
  have hc : ((fun x => chord w x) ∘ direction) ∘ R = (fun x => chord z x) ∘ direction := by
    funext v
    simp only [Function.comp_apply, chord_dist]
    change dist (WithLp.toLp 2 w : W d) (‖R v‖⁻¹ • R v) =
      dist (WithLp.toLp 2 z) (‖v‖⁻¹ • v)
    rw [← hR, R.norm_map, ← R.map_smul, R.isometry.dist_eq]
  rw [area, Measure.map_map (chord_meas z) direction_meas,
    Measure.map_map (chord_meas w) direction_meas, ← hc,
    ← Measure.map_map ((chord_meas w).comp direction_meas) R.continuous.measurable, invariant]

namespace Area

variable {d : ℕ}

private def pole (m : ℕ) : Point m := Fin.cons 1 (fun _ => 0)

private theorem sphere_pole : sphere (pole d) := by
  simp [sphere, pole, Fin.sum_univ_succ]

private def cone (m : ℕ) (r : ℝ) : Set (W m) :=
  {v | chord (pole m) (direction v) ≤ r} ∩ base m

private theorem cap_formula (hd : 2 ≤ d) {z : Point d} (hz : sphere z) (r : ℝ) :
    (area d).real {x | chord z x ≤ r} = (volume.real (base d))⁻¹ * volume.real (cone d r) := by
  have he := congrArg (fun μ : Measure ℝ => μ (Set.Iic r)) (area_radial hd hz sphere_pole)
  rw [Measure.map_apply (chord_meas z) measurableSet_Iic,
    Measure.map_apply (chord_meas (pole d)) measurableSet_Iic] at he
  change ((area d) ((fun x => chord z x) ⁻¹' Set.Iic r)).toReal = _
  rw [he, area, Measure.map_apply direction_meas ((chord_meas (pole d)) measurableSet_Iic),
    normalized, smul_apply, smul_eq_mul,
    Measure.restrict_apply (((chord_meas (pole d)) measurableSet_Iic).preimage direction_meas),
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  rfl

private def corner (m : ℕ) (a c : ℝ) : Point m := Fin.cons a (fun _ => c)

private theorem corner_le {a b c e : ℝ} (hab : a ≤ b) (hce : c ≤ e) :
    corner d a c ≤ corner d b e := by
  intro i
  cases i using Fin.cases
  · simpa [corner] using hab
  · simpa [corner] using hce

private def box (m : ℕ) (a b c e : ℝ) : Set (W m) :=
  WithLp.ofLp ⁻¹' Set.Icc (corner m a c) (corner m b e)

private theorem mem_box {a b c e : ℝ} {v : W d} :
    v ∈ box d a b c e ↔
      (a ≤ v 0 ∧ v 0 ≤ b) ∧ ∀ i : Fin d, c ≤ v i.succ ∧ v i.succ ≤ e := by
  change (corner d a c ≤ WithLp.ofLp v ∧ WithLp.ofLp v ≤ corner d b e) ↔ _
  constructor
  · rintro ⟨hl, hu⟩
    refine ⟨?_, fun i => ?_⟩
    · simpa [corner] using And.intro (hl 0) (hu 0)
    · simpa [corner] using And.intro (hl i.succ) (hu i.succ)
  · rintro ⟨h, ht⟩
    constructor <;> intro i <;> cases i using Fin.cases
    · simpa [corner] using h.1
    · rename_i j
      simpa [corner] using (ht j).1
    · simpa [corner] using h.2
    · rename_i j
      simpa [corner] using (ht j).2

private theorem volume_box {a b c e : ℝ} (hab : a ≤ b) (hce : c ≤ e) :
    volume.real (box d a b c e) = (b-a)*(e-c)^d := by
  rw [measureReal_def, box, (PiLp.volume_preserving_ofLp (Fin (d+1))).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi_toReal (corner_le hab hce),
    Fin.prod_univ_succ]
  simp [corner]

private theorem box_finite (a b c e : ℝ) : volume (box d a b c e) ≠ ⊤ := by
  rw [box, (PiLp.volume_preserving_ofLp (Fin (d+1))).measure_preimage
    measurableSet_Icc.nullMeasurableSet]
  exact isCompact_Icc.measure_lt_top.ne

private def tailSq (v : W d) := ∑ i : Fin d, (v i.succ)^2

private theorem norm_sq (v : W d) : ‖v‖^2 = (v 0)^2 + tailSq v := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  rfl

private theorem cone_sq (v : W d) :
    (‖v‖ * chord (pole d) (direction v))^2 = (‖v‖ - v 0)^2 + tailSq v := by
  by_cases hv : v = 0
  · simp [hv, tailSq]
  have he (i : Fin (d+1)) :
      ‖v‖^2 * (pole d i - direction v i)^2 = (‖v‖ * pole d i - v i)^2 := by
    change ‖v‖^2 * (pole d i - ‖v‖⁻¹ * v i)^2 = _
    rw [← mul_pow, mul_sub, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_mul]
  rw [mul_pow, chord_sq, Finset.mul_sum]
  simp only [he]
  simp only [Fin.sum_univ_succ, pole, Fin.cons_zero, Fin.cons_succ, mul_zero,
    mul_one, zero_sub, neg_sq, tailSq]

private theorem cone_subset {r : ℝ} (hr : 0 < r) :
    cone d r ⊆ box d (-1) 1 (-r) r := by
  rintro v ⟨hc, hv⟩
  have hv' := (mem_ball_zero_iff.mp hv).le
  have hp := chord_nn (pole d) (direction v)
  have hpr : ‖v‖ * chord (pole d) (direction v) ≤ r :=
    (mul_le_of_le_one_left hp hv').trans hc
  have ht : tailSq v ≤ r^2 := by
    have hs := pow_le_pow_left₀ (mul_nonneg (norm_nonneg v) hp) hpr 2
    rw [cone_sq] at hs
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans hs
  apply mem_box.mpr
  constructor
  · apply abs_le.mp
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs]
    refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg v) hv' 2)
    rw [norm_sq]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  · intro i
    apply abs_le.mp
    apply (sq_le_sq₀ (abs_nonneg _) hr.le).mp
    rw [sq_abs]
    exact (Finset.single_le_sum (f := fun j : Fin d => (v j.succ)^2)
      (fun j _ => sq_nonneg _) (mem_univ i)).trans ht

private theorem subset_cone (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 2) :
    box d (1/4) (1/2) 0 (r / (8*d)) ⊆ cone d r := by
  intro v hv
  obtain ⟨⟨ha, hb⟩, he⟩ := mem_box.mp hv
  have hdn : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hdp : (0 : ℝ) < d := by linarith
  have ht : tailSq v ≤ (r/8)^2 := by
    calc
      _ ≤ ∑ _i : Fin d, (r/(8*d))^2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (he i).1 (he i).2 2
      _ = (d : ℝ) * (r/(8*d))^2 := by simp
      _ ≤ (d : ℝ)^2 * (r/(8*d))^2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      _ = (r/8)^2 := by field_simp
  have ha' : 0 ≤ v 0 := by linarith
  have hav : v 0 ≤ ‖v‖ := by
    apply (sq_le_sq₀ ha' (norm_nonneg v)).mp
    rw [norm_sq]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  have hvp : 0 < ‖v‖ := by linarith
  constructor
  · change chord (pole d) (direction v) ≤ r
    have ht' : (‖v‖ - v 0)^2 ≤ tailSq v := by
      nlinarith only [norm_sq v, mul_nonneg ha' (sub_nonneg.mpr hav)]
    have hrn : r/4 ≤ ‖v‖ * r := by nlinarith [mul_le_mul_of_nonneg_right (ha.trans hav) hr.le]
    apply (mul_le_mul_iff_right₀ hvp).mp
    apply (sq_le_sq₀ (mul_nonneg hvp.le (chord_nn _ _)) (by positivity)).mp
    rw [cone_sq]
    nlinarith only [ht, ht', sq_nonneg r, pow_le_pow_left₀ (by positivity) hrn 2]
  · apply mem_ball_zero_iff.mpr
    nlinarith only [norm_nonneg v, norm_sq v, ht, pow_le_pow_left₀ ha' hb 2,
      pow_le_pow_left₀ hr.le hr' 2]

end Area

theorem area_bounds {d : ℕ} (hd : 2 ≤ d) :
    ∃ l u : ℝ, 0 < l ∧ l < u ∧ ∀ z : Point d, sphere z → ∀ r : ℝ, 0 < r → r ≤ 2 →
      2*l*r^d ≤ (area d).real {x | chord z x ≤ r} ∧
      (area d).real {x | chord z x ≤ r} ≤ u/2*r^d := by
  let M := (volume.real (base d))⁻¹
  let A := M * (1/4) * (1/(8*d))^d
  let B := M * 2 * 2^d
  have hdp : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hM : 0 < M := inv_pos.mpr (ENNReal.toReal_pos base_pos measure_ball_ne_top)
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨A/2, 2*(B+A), by positivity, by linarith, ?_⟩
  intro z hz r hr hr'
  rw [cap_formula hd hz]
  have hf : volume (cone d r) ≠ ⊤ :=
    (measure_mono (show cone d r ⊆ base d from Set.inter_subset_right) |>.trans_lt measure_ball_lt_top).ne
  constructor
  · calc
      _ = M * volume.real (box d (1/4) (1/2) 0 (r/(8*d))) := by
        rw [volume_box (by norm_num) (by positivity), sub_zero,
          show r/(8*(d:ℝ)) = 1/(8*d) * r by ring, mul_pow]
        unfold A
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_mono (subset_cone hd hr hr') hf) hM.le
  · calc
      _ ≤ M * volume.real (box d (-1) 1 (-r) r) :=
        mul_le_mul_of_nonneg_left (measureReal_mono (cone_subset hr) (box_finite _ _ _ _)) hM.le
      _ = B * r^d := by
        rw [volume_box (by norm_num) (by linarith), show r - -r = 2*r by ring, mul_pow]
        unfold B
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end PotentialRange

end

noncomputable section
open Finset MeasureTheory Filter Topology
namespace PotentialRange

variable {d N : ℕ}

/-- An upper cap estimate at arbitrarily small radii excludes every atom. -/
theorem dyadic_chord_pos {μ : Measure (Point d)} [IsFiniteMeasure μ]
    (hd : 0 < d) {z : Point d} {u : ℝ}
    (hcap : ∀ r : ℝ, 0 < r → r ≤ 2 →
      μ.real {x | chord z x ≤ r} ≤ u * r^d) :
    ∀ᵐ x ∂μ, 0 < chord z x := by
  let b : ℝ := 1/2
  have hb : 0 < b := by norm_num [b]
  have hb1 : b < 1 := by norm_num [b]
  have hlim : Tendsto (fun n : ℕ => u * (b^d)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_pos hb d).le
      (pow_lt_one₀ hb.le hb1 hd.ne')).const_mul u
  rw [ae_iff, ← measureReal_eq_zero_iff (measure_ne_top μ _)]
  refine le_antisymm (ge_of_tendsto' hlim ?_) measureReal_nonneg
  intro n
  rw [pow_right_comm b d n]
  refine le_trans (measureReal_mono ?_) (hcap (b^n) (pow_pos hb n)
    ((pow_le_one₀ hb.le hb1.le).trans (by norm_num)))
  intro x hx
  exact (le_of_not_gt hx).trans (pow_pos hb n).le

theorem dyadic_kernel_measurable (s : ℝ) : Measurable (kernel s) := by
  change Measurable (fun r => kernel s r)
  unfold kernel
  split_ifs <;> fun_prop

theorem dyadic_chord_measurable (z : Point d) : Measurable (fun x => chord z x) := by
  unfold chord
  fun_prop

private theorem dyadic_near {s r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ‖kernel s r‖ ≤ r ^ (-max s 1) := by
  have hs : s ≤ max s 1 := le_max_left _ _
  have h1 : (1:ℝ) ≤ max s 1 := le_max_right _ _
  rw [Real.norm_eq_abs]
  unfold kernel
  split_ifs with h h0
  · rw [abs_of_nonneg (Real.rpow_nonneg hr.le _)]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (neg_le_neg hs)
  · rw [abs_of_nonneg (neg_nonneg.mpr (Real.log_nonpos hr.le hr1)), ← Real.log_inv]
    refine le_trans (Real.log_le_sub_one_of_pos (inv_pos.mpr hr)) ?_
    refine (sub_le_self _ zero_le_one).trans ?_
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (neg_le_neg h1)
  · rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg hr.le _)]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (neg_le_neg hs)

private theorem dyadic_far {s r : ℝ} (hs : -2 < s) (hr : 1 ≤ r) (hr2 : r ≤ 2) :
    ‖kernel s r‖ ≤ 1 + (2:ℝ)^(2:ℝ) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rw [Real.norm_eq_abs]
  unfold kernel
  split_ifs with h h0
  · rw [abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
    exact (Real.rpow_le_one_of_one_le_of_nonpos hr (neg_nonpos.mpr h.le)).trans
      (le_add_of_nonneg_right (by positivity))
  · rw [abs_neg, abs_of_nonneg (Real.log_nonneg hr)]
    exact (Real.log_le_sub_one_of_pos hr0).trans
      ((show r - 1 ≤ 1 by linarith only [hr2]).trans (le_add_of_nonneg_right (by positivity)))
  · rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
    exact (Real.rpow_le_rpow hr0.le hr2 (neg_nonneg.mpr (le_of_not_gt h))).trans
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by linarith only [hs])).trans
        (le_add_of_nonneg_left zero_le_one))

/-- No area formula is needed. On each dyadic shell, the logarithm is controlled
by the inverse chord, and every other kernel by the same or a higher power. -/
theorem dyadic_kernel_integrable {μ : Measure (Point d)} [IsFiniteMeasure μ]
    {s : ℝ} (hd : 2 ≤ d) (hs : -2 < s) (hsd : s < (d:ℝ)) (hμ : ∀ᵐ x ∂μ, sphere x)
    {z : Point d} (hz : sphere z) {u : ℝ}
    (hcap : ∀ r : ℝ, 0 < r → r ≤ 2 →
      μ.real {x | chord z x ≤ r} ≤ u * r^d) :
    Integrable (fun x => kernel s (chord z x)) μ := by
  let f : Point d → ℝ := fun x => kernel s (chord z x)
  let b : ℝ := 1/2
  let q : ℝ := max s 1
  have hb : 0 < b := by norm_num [b]
  have hb1 : b < 1 := by norm_num [b]
  have hq : 0 < q := zero_lt_one.trans_le (le_max_right _ _)
  have hqd : q < (d:ℝ) := max_lt hsd (by exact_mod_cast (show 1 < d by omega))
  have hm := dyadic_chord_measurable z
  have hf : Measurable f := (dyadic_kernel_measurable s).comp hm
  let A : ℕ → Set (Point d) := fun n => {x | b^(n+1) < chord z x ∧ chord z x ≤ b^n}
  let B : Set (Point d) := {x | 1 ≤ chord z x ∧ chord z x ≤ 2}
  have ma (n : ℕ) : MeasurableSet (A n) :=
    (measurableSet_lt measurable_const hm).inter (measurableSet_le hm measurable_const)
  have mb : MeasurableSet B :=
    (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)
  have hbound (n : ℕ) (x : Point d) (hx : x ∈ A n) :
      ‖f x‖ ≤ (b^(n+1))^(-q) := by
    have hr : 0 < chord z x := (pow_pos hb _).trans hx.1
    exact (dyadic_near hr (hx.2.trans (pow_le_one₀ hb.le hb1.le))).trans
      (Real.rpow_le_rpow_of_nonpos (pow_pos hb _) hx.1.le (neg_nonpos.mpr hq.le))
  have ha : IntegrableOn f (⋃ n, A n) μ := by
    refine integrableOn_iUnion_of_summable_integral_norm (fun n => ?_) ?_
    · apply Measure.integrableOn_of_bounded (M := (b^(n+1))^(-q)) (measure_ne_top _ _)
        hf.aestronglyMeasurable
      exact (ae_restrict_mem (ma n)).mono (hbound n)
    · have hratio : b^(-q) * b^d < 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hb]
        exact Real.rpow_lt_one hb.le hb1 (by linarith only [hqd])
      have hser := (summable_geometric_of_lt_one
        (mul_nonneg (Real.rpow_nonneg hb.le (-q)) (pow_pos hb d).le) hratio).mul_left
          (b^(-q) * u)
      refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _)
        (fun n => ?_) hser
      calc
        _ ≤ (b^(n+1))^(-q) * μ.real (A n) := by
          apply le_trans (le_abs_self _)
          rw [← Real.norm_eq_abs]
          exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
            (fun x hx => by rw [norm_norm]; exact hbound n x hx)
        _ ≤ (b^(n+1))^(-q) * (u * (b^n)^d) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact le_trans (measureReal_mono (fun x hx => hx.2))
            (hcap (b^n) (pow_pos hb _) ((pow_le_one₀ hb.le hb1.le).trans (by norm_num)))
        _ = b^(-q) * u * (b^(-q) * b^d)^n := by
          rw [← Real.rpow_natCast_mul hb.le, mul_comm ((n+1 : ℕ) : ℝ),
            Real.rpow_mul_natCast hb.le, pow_succ, pow_right_comm b n d, mul_pow]
          ring
  have hfar : IntegrableOn f B μ := by
    apply Measure.integrableOn_of_bounded (M := 1 + (2:ℝ)^(2:ℝ)) (measure_ne_top _ _)
      hf.aestronglyMeasurable
    exact (ae_restrict_mem mb).mono fun x hx => dyadic_far hs hx.1 hx.2
  have hcov : ∀ᵐ x ∂μ, x ∈ (⋃ n, A n) ∪ B := by
    filter_upwards [hμ, dyadic_chord_pos (by omega : 0 < d) hcap] with x hx hp
    rcases le_total (chord z x) 1 with he | he
    · obtain ⟨n, hn⟩ := exists_nat_pow_near_of_lt_one hp he hb hb1
      exact Or.inl (Set.mem_iUnion.mpr ⟨n, hn⟩)
    · exact Or.inr ⟨he, by nlinarith only [chord_sq_bound hz hx]⟩
  have hi := ha.union hfar
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hcov] at hi
  exact hi


/-- A single free replacement bounds the row at the optimum by its spherical
mean. Summing the rows needs neither positive energy nor a lower bound on N. -/
theorem dyadic_cost {μ : Measure (Point d)} [IsProbabilityMeasure μ] {s I : ℝ}
    (hμ : ∀ᵐ y ∂μ, sphere y)
    (hI : ∀ z : Point d, sphere z → Integrable (fun y => kernel s (chord z y)) μ ∧
      (∫ y, kernel s (chord z y) ∂μ) = I ∧ (∀ᵐ y ∂μ, 0 < chord z y))
    (x : Fin N → Point d) (hb : best s x) :
    cost s x ≤ (N:ℝ)*((N:ℝ)-1)*I := by
  have ha : ∀ᵐ y ∂μ, ∀ j, 0 < chord (x j) y :=
    ae_all_iff.2 fun j => (hI (x j) (hb.1.1 j)).2.2
  have hlo (i : Fin N) : omitted s x i (x i) ≤ ((N:ℝ)-1)*I := by
    let F (j : Fin N) (y : Point d) : ℝ := if i=j then 0 else kernel s (chord (x j) y)
    have hfi (j : Fin N) (_ : j ∈ (univ : Finset (Fin N))) : Integrable (F j) μ := by
      by_cases hij : i=j
      · simpa only [F, hij, ite_true] using (integrable_const (μ:=μ) (0:ℝ))
      · simpa only [F, ite_eq_right hij] using (hI (x j) (hb.1.1 j)).1
    have hle : (fun _ : Point d => omitted s x i (x i)) ≤ᵐ[μ] fun y => ∑ j, F j y := by
      filter_upwards [hμ, ha] with y hy hf
      have hc : ∀ j, y ≠ x j := by
        intro j he
        have hp := hf j
        rw [he, chord_self] at hp
        exact (lt_irrefl _ hp)
      refine (move_min hb i y hy (fun _ => hc)).trans_eq ?_
      unfold omitted
      refine sum_congr rfl fun j _ => ?_
      unfold F
      rw [chord_symm y (x j)]
    have h := integral_mono_ae (integrable_const _) (integrable_finsetSum univ hfi) hle
    rw [integral_const, probReal_univ, one_smul, integral_finsetSum univ hfi] at h
    refine h.trans_eq ?_
    calc
      _ = ∑ j : Fin N, (I - if i = j then I else 0) := by
        refine sum_congr rfl fun j _ => ?_
        by_cases hij : i=j
        · simp [F,hij]
        · simpa [F,hij] using (hI (x j) (hb.1.1 j)).2.1
      _ = _ := by rw [sum_sub_distrib]; simp [sub_mul]
  change (∑ i, omitted s x i (x i)) ≤ _
  exact (sum_le_sum (fun i _ => hlo i)).trans_eq (by simp [mul_assoc])

theorem large_scale_energy {d : ℕ} {s : ℝ} (hd : 2 ≤ d) (hs : -2 < s) (hsd : s < (d:ℝ)) :
    ∃ I : ℝ, (∀ z : Point d, sphere z →
      Integrable (fun x => kernel s (chord z x)) (area d) ∧
      (∫ x, kernel s (chord z x) ∂area d) = I ∧ (∀ᵐ x ∂area d, 0 < chord z x)) ∧
      (∀ {N : ℕ} (x : Fin N → Point d), best s x → cost s x ≤ (N:ℝ)*((N:ℝ)-1)*I) := by
  obtain ⟨l,u,_,_,hcap⟩ := area_bounds hd
  obtain ⟨w,hw⟩ := (ae_sphere (d:=d)).exists
  let I := ∫ x, kernel s (chord w x) ∂area d
  have hmap (z : Point d) :
      (∫ r, kernel s r ∂(area d).map (fun x => chord z x)) =
        ∫ x, kernel s (chord z x) ∂area d :=
    integral_map (dyadic_chord_measurable z).aemeasurable
      (dyadic_kernel_measurable s).aestronglyMeasurable
  have hI (z : Point d) (hz : sphere z) :
      Integrable (fun x => kernel s (chord z x)) (area d) ∧
      (∫ x, kernel s (chord z x) ∂area d) = I ∧ (∀ᵐ x ∂area d, 0 < chord z x) := by
    have hu (r : ℝ) (hr : 0 < r) (hr2 : r ≤ 2) := (hcap z hz r hr hr2).2
    refine ⟨dyadic_kernel_integrable hd hs hsd ae_sphere hz hu, ?_,
      dyadic_chord_pos (by omega : 0 < d) hu⟩
    rw [← hmap z, area_radial hd hz hw, hmap w]
  exact ⟨I, hI, fun {_} => dyadic_cost ae_sphere hI⟩

end PotentialRange
end
