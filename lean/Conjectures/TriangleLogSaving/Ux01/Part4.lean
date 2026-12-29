import Conjectures.TriangleLogSaving.Ux01.Part3

noncomputable section

namespace Ux01Proof

open MeasureTheory Finset Filter Topology ZetaWindow HalfLog Uz03Proof
open scoped Classical Real

lemma hMod_vert_dist_pos {w₀ : ℂ} (hw0 : w₀ ≠ 0) (hav : ∀ s : ℝ, 0 < s → hMod (1 + Complex.I * (s : ℂ)) ≠ w₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, 0 < s → c ≤ ‖hMod (1 + Complex.I * (s : ℂ)) - w₀‖ := by
  obtain ⟨e₁, _, he₁, _, hhigh⟩ := hMod_high_exact
  obtain ⟨_, _, _, _, _, d₂, _, _, _, _, _, hd₂, hcone⟩ := hMod_cone_exact
  have hw_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw0
  let δ : ℝ := min (1 / 2) (π * ‖w₀‖ / (2 * d₂ + 1))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  obtain ⟨Y₀_nat, hY₀_nat⟩ := exists_nat_gt ((2 * ‖w₀‖ + 1) / (e₁ * π) + 2)
  let Y₀ : ℝ := (Y₀_nat : ℝ)
  have hY₀_ge : 2 < Y₀ := by
    dsimp only [Y₀]; linarith [show (0 : ℝ) ≤ (2 * ‖w₀‖ + 1) / (e₁ * π) by positivity]
  have hsmall : ∀ s : ℝ, 0 < s → s ≤ δ → ‖w₀‖ / 2 ≤ ‖hMod (1 + Complex.I * (s : ℂ)) - w₀‖ := by
    intro s hs hle
    have hv_im : (Complex.I * (s : ℂ)).im = s := by simp
    have hh := (hcone (Complex.I * (s : ℂ)) (by rwa [hv_im]) (by rw [hv_im]; linarith [min_le_left (1 / 2 : ℝ) (π * ‖w₀‖ / (2 * d₂ + 1))])
      (by simp [hs.le])).2.2.2
    have hY_lo : 1 / (2 * s) ≤ (-1 / (Complex.I * (s : ℂ))).im := by
      have := (cone_inv_im (v := Complex.I * (s : ℂ)) (by rwa [hv_im]) (by simp [hs.le])).1
      rwa [hv_im] at this
    have hexp_le : Real.exp (-2 * π * (-1 / (Complex.I * (s : ℂ))).im) ≤ Real.exp (-π / s) := by
      apply Real.exp_le_exp.mpr
      have h1 : 2 * π * (1 / (2 * s)) = π / s := by field_simp [hs.ne']
      have h2 := mul_le_mul_of_nonneg_left hY_lo (by positivity : (0 : ℝ) ≤ 2 * π)
      have ha1 : -2 * π * (-1 / (Complex.I * (s : ℂ))).im = -(2 * π * (-1 / (Complex.I * (s : ℂ))).im) := by ring
      have ha2 : -π / s = -(π / s) := by ring
      linarith
    have he1 := exp_neg_inv_le_pow π Real.pi_pos 1 hs
    simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one] at he1
    have hle_d : δ ≤ π * ‖w₀‖ / (2 * d₂ + 1) := min_le_right _ _
    have h1 : d₂ * (s / π) ≤ ‖w₀‖ / 2 := by
      have h2 : d₂ * (s / π) ≤ d₂ * (δ / π) := by gcongr
      have h3 : δ / π ≤ ‖w₀‖ / (2 * d₂ + 1) := by
        rw [div_le_iff₀ Real.pi_pos]
        calc δ ≤ π * ‖w₀‖ / (2 * d₂ + 1) := hle_d
          _ = ‖w₀‖ / (2 * d₂ + 1) * π := by ring
      have h4 : d₂ * (δ / π) ≤ ‖w₀‖ / 2 := by
        have := mul_le_mul_of_nonneg_left h3 hd₂.le
        refine this.trans ?_; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      exact h2.trans h4
    have hhh := hh.trans ((mul_le_mul_of_nonneg_left (hexp_le.trans he1) hd₂.le).trans h1)
    have htri := norm_sub_norm_le w₀ (hMod (1 + Complex.I * (s : ℂ)))
    rw [norm_sub_rev] at htri; linarith
  have hlarge : ∀ s : ℝ, Y₀ ≤ s → ‖w₀‖ ≤ ‖hMod (1 + Complex.I * (s : ℂ)) - w₀‖ := by
    intro s hs
    have h1 := (hhigh (1 + Complex.I * (s : ℂ)) (by simp; linarith)).1
    have him : (1 + Complex.I * (s : ℂ)).im = s := by simp
    rw [him] at h1
    have hexp : π * s ≤ Real.exp (π * s) := by linarith [Real.add_one_le_exp (π * s)]
    have h2 : 2 * ‖w₀‖ ≤ e₁ * Real.exp (π * s) := by
      have h3 : (2 * ‖w₀‖ + 1) / (e₁ * π) < Y₀ := by dsimp only [Y₀]; linarith
      have h4 := (div_lt_iff₀ (by positivity : 0 < e₁ * π)).mp h3
      have h5 : e₁ * (π * Y₀) ≤ e₁ * (π * s) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs Real.pi_pos.le) he₁.le
      exact (by linarith : 2 * ‖w₀‖ ≤ e₁ * (π * Y₀)).trans
        (h5.trans (mul_le_mul_of_nonneg_left hexp he₁.le))
    have h3 : 2 * ‖w₀‖ ≤ ‖hMod (1 + Complex.I * (s : ℂ))‖ := h2.trans h1
    have htri := norm_sub_norm_le (hMod (1 + Complex.I * (s : ℂ))) w₀
    linarith
  have hcont : ContinuousOn (fun s : ℝ => ‖hMod (1 + Complex.I * (s : ℂ)) - w₀‖) (Set.Icc δ Y₀) := by
    intro s hs
    have him : 0 < (1 + Complex.I * (s : ℂ)).im := by simp; linarith [hs.1]
    have hc : ContinuousAt (fun u : ℝ => (1 : ℂ) + Complex.I * (u : ℂ)) s := by fun_prop
    exact (((hMod_diff him).continuousAt.comp (f := fun u : ℝ => (1 : ℂ) + Complex.I * (u : ℂ)) hc).sub
      continuousAt_const).norm.continuousWithinAt
  have hne : (Set.Icc δ Y₀).Nonempty := ⟨δ, le_rfl, by linarith [min_le_left (1 / 2 : ℝ) (π * ‖w₀‖ / (2 * d₂ + 1))]⟩
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
  have hs₀_pos : 0 < ‖hMod (1 + Complex.I * (s₀ : ℂ)) - w₀‖ :=
    norm_sub_pos_iff.mpr (hav s₀ (lt_of_lt_of_le hδ_pos hs₀.1))
  refine ⟨min (‖w₀‖ / 2) ‖hMod (1 + Complex.I * (s₀ : ℂ)) - w₀‖, lt_min (half_pos hw_pos) hs₀_pos, fun s hs => ?_⟩
  rcases le_or_gt s δ with hlo | hmid
  · exact (min_le_left _ _).trans (hsmall s hs hlo)
  · rcases le_or_gt s Y₀ with hleY | hhi
    · exact (min_le_right _ _).trans (hmin ⟨hmid.le, hleY⟩)
    · exact (min_le_left _ _).trans (by linarith [hlarge s hhi.le])

lemma A_ker_diff (l : ℕ) {z : ℂ} (hz : 0 < z.im) (hth : jacobiTheta z ≠ 0) (hh : hMod z ≠ 0)
    (hav : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, hMod (arc t) ≠ hMod z) (x : ℝ) :
    DifferentiableAt ℂ (fun ζ : ℂ => A_ker l ζ x) z := by
  obtain ⟨c, hc, hdist⟩ := hMod_arc_dist_pos hh hav
  obtain ⟨Cw, hCw, hwb⟩ := waveDeriv_bound 2 l (by norm_num)
  obtain ⟨Cth, hCth, hth_dec⟩ := theta_cone_superdecay (l + 2)
  have hopen : IsOpen {ζ : ℂ | 0 < ζ.im ∧ jacobiTheta ζ ≠ 0 ∧ ‖hMod ζ - hMod z‖ < c / 2} := by
    have h1 : IsOpen {ζ : ℂ | 0 < ζ.im} := isOpen_lt continuous_const Complex.continuous_im
    have hcont_th : ContinuousOn jacobiTheta {ζ : ℂ | 0 < ζ.im} := fun ζ hζ => (continuousAt_jacobiTheta hζ).continuousWithinAt
    have hcont_h : ContinuousOn hMod {ζ : ℂ | 0 < ζ.im} := fun ζ hζ => (hMod_diff hζ).continuousAt.continuousWithinAt
    rw [isOpen_iff_mem_nhds]
    intro ζ hζ
    filter_upwards [h1.mem_nhds hζ.1, (continuousAt_jacobiTheta hζ.1).eventually_ne hζ.2.1,
      ((hMod_diff hζ.1).continuousAt.sub continuousAt_const).norm.eventually (gt_mem_nhds hζ.2.2)] with ξ h1' h2' h3'
    exact ⟨h1', h2', h3'⟩
  have hz_mem : z ∈ {ζ : ℂ | 0 < ζ.im ∧ jacobiTheta ζ ≠ 0 ∧ ‖hMod ζ - hMod z‖ < c / 2} :=
    ⟨hz, hth, by simpa using half_pos hc⟩
  obtain ⟨R, hR, hR_sub⟩ := Metric.isOpen_iff.mp hopen z hz_mem
  let r : ℝ := R / 3
  have hr : 0 < r := by positivity
  have hcl_sub : Metric.closedBall z (2 * r) ⊆ {ζ : ℂ | 0 < ζ.im ∧ jacobiTheta ζ ≠ 0 ∧ ‖hMod ζ - hMod z‖ < c / 2} :=
    (Metric.closedBall_subset_ball (by dsimp only [r]; linarith)).trans hR_sub
  have hcont_M : ContinuousOn (fun ζ : ℂ => ‖deriv hMod ζ‖ / (π * ‖jacobiTheta ζ‖ ^ 3)) (Metric.closedBall z (2 * r)) := by
    intro ζ hζ
    have hm := hcl_sub hζ
    have hdh := (hMod_analyticAt hm.1).deriv.continuousAt.norm
    have hth' := ((continuousAt_jacobiTheta hm.1).norm.pow 3).const_mul π
    exact (hdh.div hth' (mul_ne_zero Real.pi_pos.ne' (pow_ne_zero 3 (norm_ne_zero_iff.mpr hm.2.1)))).continuousWithinAt
  obtain ⟨Mz, hMz⟩ := (isCompact_closedBall z (2 * r)).exists_bound_of_continuousOn hcont_M
  let M : ℝ := 2 * (max Mz 1 * Cth * Cw * Real.exp ((1 / 2 - 2 * ((2 : ℕ) : ℝ)) * x) / (c / 2))
  unfold A_ker
  refine HalfLog.WaveMellin.diff_integral hr (integrableOn_const (C := M) measure_Ioo_lt_top.ne) ?_ ?_
  · intro w hw
    have hm := hcl_sub (Metric.ball_subset_closedBall hw)
    have hcont : ContinuousOn (fun t : ℝ => speed t * K (arc t) w * waveDeriv l (arc t) x) (Set.Ioo (-1 : ℝ) 1) := by
      intro t ht
      have hpos := arc_pos ht
      have hden : hMod (arc t) - hMod w ≠ 0 := by
        intro h0
        have htri := norm_sub_norm_le (hMod (arc t) - hMod z) (hMod w - hMod z)
        have heq : (hMod (arc t) - hMod z) - (hMod w - hMod z) = hMod (arc t) - hMod w := by ring
        rw [heq, h0, norm_zero] at htri
        linarith [hdist t ht, hm.2.2]
      have hK_c : ContinuousAt (fun u : ℝ => K (arc u) w) t := by
        unfold K
        exact (((((continuousAt_jacobiTheta hpos).comp (f := arc) arc_cont.continuousAt).pow 3).div continuousAt_const
          (pow_ne_zero 3 hm.2.1)).mul continuousAt_const).div
          (((hMod_diff hpos).continuousAt.comp (f := arc) arc_cont.continuousAt).sub continuousAt_const) hden
      have hw_c : ContinuousAt (fun u : ℝ => waveDeriv l (arc u) x) t :=
        (waveDeriv_diff_z l hpos x).continuousAt.comp (f := arc) arc_cont.continuousAt
      exact ((speed_cont.continuousAt.mul hK_c).mul hw_c).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    intro w hw
    have hpos := arc_pos ht
    have hm := hcl_sub (Metric.ball_subset_closedBall hw)
    have hden_ge : c / 2 ≤ ‖hMod (arc t) - hMod w‖ := by
      have htri := norm_sub_norm_le (hMod (arc t) - hMod z) (hMod w - hMod z)
      have heq : (hMod (arc t) - hMod z) - (hMod w - hMod z) = hMod (arc t) - hMod w := by ring
      rw [heq] at htri; linarith [hdist t ht, hm.2.2]
    have hden_ne : hMod (arc t) - hMod w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hc) hden_ge)
    refine ⟨?_, ?_⟩
    · exact ((K_diff_right (arc t) hm.1 hm.2.1 hden_ne).const_mul (speed t)).mul_const _
    · have h1 : ‖speed t * K (arc t) w * waveDeriv l (arc t) x‖ =
          ‖speed t‖ * (‖deriv hMod w‖ / (π * ‖jacobiTheta w‖ ^ 3) *
            (‖jacobiTheta (arc t)‖ ^ 3 * ‖waveDeriv l (arc t) x‖) / ‖hMod (arc t) - hMod w‖) := by
        rw [norm_mul, norm_mul, K_norm_eq]
        have hthw : 0 < ‖jacobiTheta w‖ ^ 3 := pow_pos (norm_pos_iff.mpr hm.2.1) 3
        field_simp [Real.pi_pos.ne', hthw.ne']
      rw [h1]
      have hMz_w : ‖deriv hMod w‖ / (π * ‖jacobiTheta w‖ ^ 3) ≤ max Mz 1 := by
        have h := hMz w (Metric.ball_subset_closedBall hw)
        rw [Real.norm_of_nonneg (by positivity)] at h
        exact h.trans (le_max_left _ _)
      have him_le1 : (arc t).im ≤ 1 := by rw [arc_im, div_le_one (by positivity)]; nlinarith
      have hth_t := hth_dec (arc t) hpos him_le1 (arc_cone ht)
      have hwb_t := hwb (arc t) hpos x
      rw [arc_norm] at hwb_t
      have hprod : ‖jacobiTheta (arc t)‖ ^ 3 * ‖waveDeriv l (arc t) x‖ ≤
          Cth * Cw * Real.exp ((1 / 2 - 2 * ((2 : ℕ) : ℝ)) * x) := by
        calc ‖jacobiTheta (arc t)‖ ^ 3 * ‖waveDeriv l (arc t) x‖
            ≤ (Cth * (arc t).im ^ (l + 2)) *
                (Cw * (1 / (arc t).im) ^ l * ((arc t).im ^ 2)⁻¹ * Real.exp ((1 / 2 - 2 * ((2 : ℕ) : ℝ)) * x)) :=
              mul_le_mul hth_t hwb_t (norm_nonneg _) (by positivity)
          _ = Cth * Cw * Real.exp ((1 / 2 - 2 * ((2 : ℕ) : ℝ)) * x) := by
              rw [pow_add, one_div, inv_pow]
              field_simp [pow_ne_zero l hpos.ne', pow_ne_zero 2 hpos.ne']
      have hnum : ‖deriv hMod w‖ / (π * ‖jacobiTheta w‖ ^ 3) *
          (‖jacobiTheta (arc t)‖ ^ 3 * ‖waveDeriv l (arc t) x‖) ≤
          max Mz 1 * Cth * Cw * Real.exp ((1 / 2 - 2 * ((2 : ℕ) : ℝ)) * x) := by
        have := mul_le_mul hMz_w hprod (by positivity) (by positivity)
        linarith
      have hq := div_le_div₀ (by positivity) hnum (half_pos hc) hden_ge
      exact mul_le_mul (speed_bound t) hq (by positivity) (by norm_num)

lemma B_ker_diff (l : ℕ) {z : ℂ} (hz : 0 < z.im) (hth : jacobiTheta z ≠ 0) (hh : hMod z ≠ 0)
    (hav : ∀ s : ℝ, 0 < s → hMod (1 + Complex.I * (s : ℂ)) ≠ hMod z) (x : ℝ) :
    DifferentiableAt ℂ (fun ζ : ℂ => B_ker l ζ x) z := by
  obtain ⟨c, hc, hdist⟩ := hMod_vert_dist_pos hh hav
  obtain ⟨Cw, hCw, hwb⟩ := waveDeriv_bound 2 l (by norm_num)
  obtain ⟨Cth, hCth, hth_dec⟩ := theta_cone_superdecay (l + 2)
  have hopen : IsOpen {ζ : ℂ | 0 < ζ.im ∧ jacobiTheta ζ ≠ 0 ∧ ‖hMod ζ - hMod z‖ < c / 2} := by
    have h1 : IsOpen {ζ : ℂ | 0 < ζ.im} := isOpen_lt continuous_const Complex.continuous_im
    rw [isOpen_iff_mem_nhds]
    intro ζ hζ
    filter_upwards [h1.mem_nhds hζ.1, (continuousAt_jacobiTheta hζ.1).eventually_ne hζ.2.1,
      ((hMod_diff hζ.1).continuousAt.sub continuousAt_const).norm.eventually (gt_mem_nhds hζ.2.2)] with ξ h1' h2' h3'
    exact ⟨h1', h2', h3'⟩
  have hz_mem : z ∈ {ζ : ℂ | 0 < ζ.im ∧ jacobiTheta ζ ≠ 0 ∧ ‖hMod ζ - hMod z‖ < c / 2} :=
    ⟨hz, hth, by simpa using half_pos hc⟩
  obtain ⟨R, hR, hR_sub⟩ := Metric.isOpen_iff.mp hopen z hz_mem
  let r : ℝ := R / 3
  have hr : 0 < r := by positivity
  have hcl_sub : Metric.closedBall z (2 * r) ⊆ {ζ : ℂ | 0 < ζ.im ∧ jacobiTheta ζ ≠ 0 ∧ ‖hMod ζ - hMod z‖ < c / 2} :=
    (Metric.closedBall_subset_ball (by dsimp only [r]; linarith)).trans hR_sub
  have hcont_M : ContinuousOn (fun ζ : ℂ => ‖deriv hMod ζ‖ / (π * ‖jacobiTheta ζ‖ ^ 3)) (Metric.closedBall z (2 * r)) := by
    intro ζ hζ
    have hm := hcl_sub hζ
    have hdh := (hMod_analyticAt hm.1).deriv.continuousAt.norm
    have hth' := ((continuousAt_jacobiTheta hm.1).norm.pow 3).const_mul π
    exact (hdh.div hth' (mul_ne_zero Real.pi_pos.ne' (pow_ne_zero 3 (norm_ne_zero_iff.mpr hm.2.1)))).continuousWithinAt
  obtain ⟨Mz, hMz⟩ := (isCompact_closedBall z (2 * r)).exists_bound_of_continuousOn hcont_M
  let Mz' : ℝ := max Mz 1
  have hMz'_pos : 0 < Mz' := by positivity
  let E : ℝ := Real.exp ((1 / 2 - 2 * ((2 : ℕ) : ℝ)) * x)
  have hE_pos : 0 < E := Real.exp_pos _
  let B₁ : ℝ := 2 * (Mz' * Cth * Cw * 2 ^ l * E / (c / 2))
  let B₂ : ℝ := 2 * (Mz' * 8 * Cw * 2 ^ l * E / (c / 2))
  let dom : ℝ → ℝ := fun s => if s ≤ 1 then B₁ else B₂ * (s ^ 2)⁻¹
  have hdom_int : IntegrableOn dom (Set.Ioi (0 : ℝ)) := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hunion]
    refine IntegrableOn.union ?_ ?_
    · exact IntegrableOn.congr_fun (integrableOn_const (C := B₁) measure_Ioc_lt_top.ne)
        (fun s hs => by simp [dom, hs.2]) measurableSet_Ioc
    · have hpow : IntegrableOn (fun s : ℝ => s ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
      have hpow2 : IntegrableOn (fun s : ℝ => B₂ * (s ^ 2)⁻¹) (Set.Ioi (1 : ℝ)) := by
        refine IntegrableOn.congr_fun (hpow.const_mul B₂) (fun s (hs : 1 < s) => ?_) measurableSet_Ioi
        have hs_pos : 0 < s := by linarith
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs_pos.le, Real.rpow_natCast]
      exact IntegrableOn.congr_fun hpow2 (fun s hs => by simp [dom, not_le.mpr (Set.mem_Ioi.mp hs)]) measurableSet_Ioi
  have hJ_diff : DifferentiableAt ℂ (fun ζ : ℂ => J_ker l ζ x) z := by
    unfold J_ker
    refine differentiableAt_const _ |>.mul ?_
    refine HalfLog.WaveMellin.diff_integral hr hdom_int ?_ ?_
    · intro w hw
      have hm := hcl_sub (Metric.ball_subset_closedBall hw)
      have hcont : ContinuousOn (fun s : ℝ => K (1 + Complex.I * (s : ℂ)) w *
          (waveDeriv l (1 + Complex.I * (s : ℂ)) x - waveDeriv l (-1 + Complex.I * (s : ℂ)) x))
          (Set.Ioi (0 : ℝ)) := by
        intro s hs
        have him1 : 0 < (1 + Complex.I * (s : ℂ)).im := by simp; exact hs
        have him2 : 0 < (-1 + Complex.I * (s : ℂ)).im := by simp; exact hs
        have hden : hMod (1 + Complex.I * (s : ℂ)) - hMod w ≠ 0 := by
          intro h0
          have htri := norm_sub_norm_le (hMod (1 + Complex.I * (s : ℂ)) - hMod z) (hMod w - hMod z)
          have heq : (hMod (1 + Complex.I * (s : ℂ)) - hMod z) - (hMod w - hMod z) =
              hMod (1 + Complex.I * (s : ℂ)) - hMod w := by ring
          rw [heq, h0, norm_zero] at htri; linarith [hdist s hs, hm.2.2]
        have hc1 : ContinuousAt (fun u : ℝ => (1 : ℂ) + Complex.I * (u : ℂ)) s := by fun_prop
        have hc2 : ContinuousAt (fun u : ℝ => (-1 : ℂ) + Complex.I * (u : ℂ)) s := by fun_prop
        have hK_c : ContinuousAt (fun u : ℝ => K (1 + Complex.I * (u : ℂ)) w) s := by
          unfold K
          exact (((((continuousAt_jacobiTheta him1).comp (f := fun u : ℝ => (1 : ℂ) + Complex.I * (u : ℂ)) hc1).pow 3).div continuousAt_const
            (pow_ne_zero 3 hm.2.1)).mul continuousAt_const).div
            (((hMod_diff him1).continuousAt.comp (f := fun u : ℝ => (1 : ℂ) + Complex.I * (u : ℂ)) hc1).sub continuousAt_const) hden
        have hw_c : ContinuousAt (fun u : ℝ => waveDeriv l (1 + Complex.I * (u : ℂ)) x -
            waveDeriv l (-1 + Complex.I * (u : ℂ)) x) s :=
          ((waveDeriv_diff_z l him1 x).continuousAt.comp (f := fun u : ℝ => (1 : ℂ) + Complex.I * (u : ℂ)) hc1).sub
            ((waveDeriv_diff_z l him2 x).continuousAt.comp (f := fun u : ℝ => (-1 : ℂ) + Complex.I * (u : ℂ)) hc2)
        exact (hK_c.mul hw_c).continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      intro w hw
      have hm := hcl_sub (Metric.ball_subset_closedBall hw)
      have hden_ge : c / 2 ≤ ‖hMod (1 + Complex.I * (s : ℂ)) - hMod w‖ := by
        have htri := norm_sub_norm_le (hMod (1 + Complex.I * (s : ℂ)) - hMod z) (hMod w - hMod z)
        have heq : (hMod (1 + Complex.I * (s : ℂ)) - hMod z) - (hMod w - hMod z) =
            hMod (1 + Complex.I * (s : ℂ)) - hMod w := by ring
        rw [heq] at htri; linarith [hdist s hs, hm.2.2]
      have hden_ne : hMod (1 + Complex.I * (s : ℂ)) - hMod w ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le (half_pos hc) hden_ge)
      refine ⟨?_, ?_⟩
      · exact (K_diff_right (1 + Complex.I * (s : ℂ)) hm.1 hm.2.1 hden_ne).mul_const _
      · have hMz_w : ‖deriv hMod w‖ / (π * ‖jacobiTheta w‖ ^ 3) ≤ Mz' := by
          have h := hMz w (Metric.ball_subset_closedBall hw)
          rw [Real.norm_of_nonneg (by positivity)] at h
          exact h.trans (le_max_left _ _)
        have hK_eq : ‖K (1 + Complex.I * (s : ℂ)) w‖ =
            (‖deriv hMod w‖ / (π * ‖jacobiTheta w‖ ^ 3)) * ‖jacobiTheta (1 + Complex.I * (s : ℂ))‖ ^ 3 /
              ‖hMod (1 + Complex.I * (s : ℂ)) - hMod w‖ := by
          rw [K_norm_eq]
          have hthw : 0 < ‖jacobiTheta w‖ ^ 3 := pow_pos (norm_pos_iff.mpr hm.2.1) 3
          field_simp [Real.pi_pos.ne', hthw.ne']
        have hn1 : ‖(1 : ℂ) + Complex.I * (s : ℂ)‖ ≤ 1 + s := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
        have hn2 : ‖(-1 : ℂ) + Complex.I * (s : ℂ)‖ ≤ 1 + s := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_neg, norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
        have hw1 := hwb (1 + Complex.I * (s : ℂ)) (by simp; exact hs) x
        have hw2 := hwb (-1 + Complex.I * (s : ℂ)) (by simp; exact hs) x
        have him1 : ((1 : ℂ) + Complex.I * (s : ℂ)).im = s := by simp
        have him2 : ((-1 : ℂ) + Complex.I * (s : ℂ)).im = s := by simp
        rw [him1] at hw1; rw [him2] at hw2
        rw [norm_mul, hK_eq]
        dsimp only [dom]
        split_ifs with hs1
        · have hrat1 : ‖(1 : ℂ) + Complex.I * (s : ℂ)‖ / s ≤ 2 / s :=
            div_le_div_of_nonneg_right (by linarith) hs.le
          have hrat2 : ‖(-1 : ℂ) + Complex.I * (s : ℂ)‖ / s ≤ 2 / s :=
            div_le_div_of_nonneg_right (by linarith) hs.le
          have hwd : ‖waveDeriv l (1 + Complex.I * (s : ℂ)) x - waveDeriv l (-1 + Complex.I * (s : ℂ)) x‖ ≤
              2 * (Cw * (2 / s) ^ l * (s ^ 2)⁻¹ * E) := by
            refine (norm_sub_le _ _).trans ?_
            have ha : ‖waveDeriv l (1 + Complex.I * (s : ℂ)) x‖ ≤ Cw * (2 / s) ^ l * (s ^ 2)⁻¹ * E :=
              hw1.trans (by gcongr)
            have hb : ‖waveDeriv l (-1 + Complex.I * (s : ℂ)) x‖ ≤ Cw * (2 / s) ^ l * (s ^ 2)⁻¹ * E :=
              hw2.trans (by gcongr)
            linarith
          have hth_s := hth_dec (1 + Complex.I * (s : ℂ)) (by simp; exact hs) (by simp; exact hs1) (Or.inl (by simp [hs.le]))
          rw [him1] at hth_s
          have hprod : ‖jacobiTheta (1 + Complex.I * (s : ℂ))‖ ^ 3 *
              ‖waveDeriv l (1 + Complex.I * (s : ℂ)) x - waveDeriv l (-1 + Complex.I * (s : ℂ)) x‖ ≤
              2 * (Cth * Cw * 2 ^ l * E) := by
            calc _ ≤ (Cth * s ^ (l + 2)) * (2 * (Cw * (2 / s) ^ l * (s ^ 2)⁻¹ * E)) :=
                  mul_le_mul hth_s hwd (norm_nonneg _) (by positivity)
              _ = 2 * (Cth * Cw * 2 ^ l * E) := by
                  rw [pow_add, div_pow]; field_simp [pow_ne_zero l hs.ne', pow_ne_zero 2 hs.ne']
          rw [div_mul_eq_mul_div, mul_assoc]
          have hnum : (‖deriv hMod w‖ / (π * ‖jacobiTheta w‖ ^ 3)) *
              (‖jacobiTheta (1 + Complex.I * (s : ℂ))‖ ^ 3 *
                ‖waveDeriv l (1 + Complex.I * (s : ℂ)) x - waveDeriv l (-1 + Complex.I * (s : ℂ)) x‖) ≤
              Mz' * (2 * (Cth * Cw * 2 ^ l * E)) := mul_le_mul hMz_w hprod (by positivity) hMz'_pos.le
          refine (div_le_div₀ (by positivity) hnum (half_pos hc) hden_ge).trans_eq ?_
          dsimp only [B₁]; ring
        · push Not at hs1
          have hrat1 : ‖(1 : ℂ) + Complex.I * (s : ℂ)‖ / s ≤ 2 := by
            rw [div_le_iff₀ hs]; linarith
          have hrat2 : ‖(-1 : ℂ) + Complex.I * (s : ℂ)‖ / s ≤ 2 := by
            rw [div_le_iff₀ hs]; linarith
          have hwd : ‖waveDeriv l (1 + Complex.I * (s : ℂ)) x - waveDeriv l (-1 + Complex.I * (s : ℂ)) x‖ ≤
              2 * (Cw * 2 ^ l * (s ^ 2)⁻¹ * E) := by
            refine (norm_sub_le _ _).trans ?_
            have ha : ‖waveDeriv l (1 + Complex.I * (s : ℂ)) x‖ ≤ Cw * 2 ^ l * (s ^ 2)⁻¹ * E :=
              hw1.trans (by gcongr)
            have hb : ‖waveDeriv l (-1 + Complex.I * (s : ℂ)) x‖ ≤ Cw * 2 ^ l * (s ^ 2)⁻¹ * E :=
              hw2.trans (by gcongr)
            linarith
          have hth_s : ‖jacobiTheta (1 + Complex.I * (s : ℂ))‖ ^ 3 ≤ 8 := by
            have h := (theta_high_bounds (w := 1 + Complex.I * (s : ℂ)) (by simp; linarith)).2
            calc _ ≤ 2 ^ 3 := pow_le_pow_left₀ (norm_nonneg _) h 3
              _ = 8 := by norm_num
          rw [div_mul_eq_mul_div, mul_assoc]
          have hprod : ‖jacobiTheta (1 + Complex.I * (s : ℂ))‖ ^ 3 *
              ‖waveDeriv l (1 + Complex.I * (s : ℂ)) x - waveDeriv l (-1 + Complex.I * (s : ℂ)) x‖ ≤
              8 * (2 * (Cw * 2 ^ l * (s ^ 2)⁻¹ * E)) := mul_le_mul hth_s hwd (norm_nonneg _) (by norm_num)
          have hnum : (‖deriv hMod w‖ / (π * ‖jacobiTheta w‖ ^ 3)) *
              (‖jacobiTheta (1 + Complex.I * (s : ℂ))‖ ^ 3 *
                ‖waveDeriv l (1 + Complex.I * (s : ℂ)) x - waveDeriv l (-1 + Complex.I * (s : ℂ)) x‖) ≤
              Mz' * (8 * (2 * (Cw * 2 ^ l * (s ^ 2)⁻¹ * E))) := mul_le_mul hMz_w hprod (by positivity) hMz'_pos.le
          refine (div_le_div₀ (by positivity) hnum (half_pos hc) hden_ge).trans_eq ?_
          dsimp only [B₂]; ring
  unfold B_ker
  exact ((waveDeriv_diff_z l hz x).const_mul 2).add hJ_diff

lemma A_ker_eq_B_ker (l : ℕ) {z : ℂ} (hz : fundOpen z) (x : ℝ) :
    A_ker l z x = B_ker l z x := by
  have hnonreal : ∀ ζ : ℂ, fundOpen ζ → (hMod ζ).im ≠ 0 → A_ker l ζ x = B_ker l ζ x := by
    intro ζ hζ hζim
    obtain ⟨Cw, hCw, hwb⟩ := waveDeriv_bound 2 l (by norm_num)
    let E : ℝ := Real.exp ((1 / 2 - 2 * ((2 : ℕ) : ℝ)) * x)
    have hE : 0 < E := Real.exp_pos _
    have hcone_w : ∀ τ : ℂ, 0 < τ.im → τ.im ≤ 1 → (|τ.re - 1| ≤ τ.im ∨ |τ.re + 1| ≤ τ.im) →
        ‖waveDeriv l τ x‖ ≤ (Cw * 3 ^ l * E) * (τ.im ^ (l + 2))⁻¹ := by
      intro τ hτ hτ1 hca
      have hre_le : |τ.re| ≤ 2 := by
        rcases hca with h1 | h2
        · rw [abs_le] at h1 ⊢; constructor <;> linarith
        · rw [abs_le] at h2 ⊢; constructor <;> linarith
      have hn_le : ‖τ‖ ≤ 3 := by
        have h1 := Complex.norm_le_abs_re_add_abs_im τ
        rw [abs_of_pos hτ] at h1; linarith
      have hw := hwb τ hτ x
      refine hw.trans ?_
      have hrat : ‖τ‖ / τ.im ≤ 3 / τ.im := div_le_div_of_nonneg_right hn_le hτ.le
      calc Cw * (‖τ‖ / τ.im) ^ l * (τ.im ^ 2)⁻¹ * E
          ≤ Cw * (3 / τ.im) ^ l * (τ.im ^ 2)⁻¹ * E := by gcongr
        _ = (Cw * 3 ^ l * E) * (τ.im ^ (l + 2))⁻¹ := by
            rw [div_pow, pow_add, mul_inv]; field_simp [pow_ne_zero l hτ.ne', pow_ne_zero 2 hτ.ne']
    have hhigh_w : ∀ τ : ℂ, 1 ≤ τ.im → |τ.re| ≤ 1 → ‖waveDeriv l τ x‖ ≤ Cw * 2 ^ l * E := by
      intro τ hτ hre
      have hτ_pos : 0 < τ.im := by linarith
      have hn_le : ‖τ‖ ≤ 2 * τ.im := by
        have h1 := Complex.norm_le_abs_re_add_abs_im τ
        rw [abs_of_pos hτ_pos] at h1; linarith
      have hrat : ‖τ‖ / τ.im ≤ 2 := by rw [div_le_iff₀ hτ_pos]; linarith
      have hinv : (τ.im ^ 2)⁻¹ ≤ 1 := by
        rw [inv_le_one₀ (by positivity)]
        have : (1 : ℝ) ^ 2 ≤ τ.im ^ 2 := pow_le_pow_left₀ zero_le_one hτ 2
        simpa using this
      have hw := hwb τ hτ_pos x
      refine hw.trans ?_
      calc Cw * (‖τ‖ / τ.im) ^ l * (τ.im ^ 2)⁻¹ * E
          ≤ Cw * 2 ^ l * 1 * E := by gcongr
        _ = Cw * 2 ^ l * E := by ring
    have hres := (K_fund_residue hζ hζim (fun τ hτ => waveDeriv_diff_z l hτ x)
      (by positivity : 0 < Cw * 3 ^ l * E) hcone_w (by positivity : 0 < Cw * 2 ^ l * E) hhigh_w).2
    unfold A_ker B_ker J_ker
    linear_combination hres
  by_cases him : (hMod z).im ≠ 0
  · exact hnonreal z hz him
  · have hinf : inFund z := ⟨hz.1.le, hz.2.1.le, hz.2.2⟩
    have hth_ne := theta_ne_zero_of_inFund hinf
    have hh_ne := hMod_ne_zero_of_inFund hinf
    obtain ⟨hav_a, hav_v⟩ := hMod_fundOpen_avoid_bdry hz
    have hcontA : ContinuousAt (fun ζ : ℂ => A_ker l ζ x) z :=
      (A_ker_diff l hz.2.2 hth_ne hh_ne hav_a x).continuousAt
    have hcontB : ContinuousAt (fun ζ : ℂ => B_ker l ζ x) z :=
      (B_ker_diff l hz.2.2 hth_ne hh_ne hav_v x).continuousAt
    have hopenF : IsOpen {ζ : ℂ | fundOpen ζ} := by
      have h1 : IsOpen {ζ : ℂ | |ζ.re| < 1} := isOpen_lt Complex.continuous_re.abs continuous_const
      have h2 : IsOpen {ζ : ℂ | (1 : ℝ) < ‖ζ‖} := isOpen_lt continuous_const continuous_norm
      have h3 : IsOpen {ζ : ℂ | (0 : ℝ) < ζ.im} := isOpen_lt continuous_const Complex.continuous_im
      exact h1.inter (h2.inter h3)
    by_contra hne
    have hpos : 0 < ‖A_ker l z x - B_ker l z x‖ := norm_sub_pos_iff.mpr hne
    have hcont_sub : ContinuousAt (fun ζ : ℂ => ‖A_ker l ζ x - B_ker l ζ x‖) z := (hcontA.sub hcontB).norm
    have hnhds : {ζ : ℂ | fundOpen ζ ∧ 0 < ‖A_ker l ζ x - B_ker l ζ x‖} ∈ 𝓝 z :=
      Filter.inter_mem (hopenF.mem_nhds hz) (hcont_sub.eventually (lt_mem_nhds hpos))
    have himg : hMod '' {ζ : ℂ | fundOpen ζ ∧ 0 < ‖A_ker l ζ x - B_ker l ζ x‖} ∈ 𝓝 (hMod z) :=
      hMod_open_map hz.2.2 (Filter.image_mem_map hnhds)
    obtain ⟨η, hη, hη_sub⟩ := Metric.mem_nhds_iff.mp himg
    let w : ℂ := hMod z + ((η / 2 : ℝ) : ℂ) * Complex.I
    have hw_mem : w ∈ Metric.ball (hMod z) η := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : w - hMod z = ((η / 2 : ℝ) : ℂ) * Complex.I := by ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hη),
        Complex.norm_I, mul_one]; linarith
    obtain ⟨ζ, ⟨hζF, hζpos⟩, hζeq⟩ := hη_sub hw_mem
    have hζim : (hMod ζ).im ≠ 0 := by
      have him0 : (hMod z).im = 0 := not_not.mp him
      rw [hζeq]; simp [w, him0]; linarith
    rw [hnonreal ζ hζF hζim, sub_self, norm_zero] at hζpos
    exact lt_irrefl _ hζpos

set_option maxHeartbeats 800000 in
lemma A_ker_inFund_bound (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, inFund z → (hMod z).re ≤ 0 → ∀ x : ℝ, 0 ≤ x →
      ‖A_ker l z x‖ ≤ C * (1 + (z.im ^ (l + 7))⁻¹) * Real.exp (-2 * x) := by
  obtain ⟨CK, hCK, hKbd⟩ := K_bound_general
  obtain ⟨Cw, hCw, hwb⟩ := waveDeriv_bound 2 l (by norm_num)
  obtain ⟨Cth, hCth, hth_dec⟩ := theta_cone_superdecay (l + 2)
  let m : ℕ := l + 5
  let C1 : ℝ := 4 * CK * Cth * Cw
  let C2 : ℝ := 4 * CK * Cw * (m.factorial : ℝ) * (16 / (3 * π)) ^ m
  let C3 : ℝ := 4 * CK * Cw * 4 ^ (l + 5)
  refine ⟨max C1 (max C2 C3), by positivity, fun z hz hre x hx => ?_⟩
  have hz_im : 0 < z.im := hz.2.2
  have hexp_x : Real.exp ((1 / 2 - 2 * ((2 : ℕ) : ℝ)) * x) ≤ Real.exp (-2 * x) :=
    Real.exp_le_exp.mpr (by push_cast; linarith)
  have hpoint : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      ‖speed t * K (arc t) z * waveDeriv l (arc t) x‖ ≤
        (max C1 (max C2 C3) / 2) * (1 + (z.im ^ (l + 7))⁻¹) * Real.exp (-2 * x) := by
    intro t ht
    have hpos := arc_pos ht
    have him1 : (arc t).im ≤ 1 := by rw [arc_im, div_le_one (by positivity)]; nlinarith
    have harc_h := hMod_arc_pos_real ht
    have hopp : (hMod (arc t)).re * (hMod z).re ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos harc_h.2.le hre
    obtain ⟨hK_hi, _, hK_cc⟩ := hKbd z (arc t) hz hpos harc_h.1 hopp
    have hwt : ‖waveDeriv l (arc t) x‖ ≤ Cw * ((arc t).im ^ (l + 2))⁻¹ * Real.exp (-2 * x) := by
      have hw := hwb (arc t) hpos x
      rw [arc_norm] at hw
      refine hw.trans ?_
      have heq : Cw * (1 / (arc t).im) ^ l * ((arc t).im ^ 2)⁻¹ = Cw * ((arc t).im ^ (l + 2))⁻¹ := by
        rw [one_div, inv_pow, pow_add, mul_inv]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hexp_x (by positivity)
    rw [norm_mul, norm_mul]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (speed_bound t) (norm_nonneg _)) (norm_nonneg _)).trans ?_
    rcases le_or_gt (3 / 4 : ℝ) z.im with hhi | hlo
    · have hK1 := hK_hi hhi
      have hth1 := hth_dec (arc t) hpos him1 (arc_cone ht)
      have h1 : 2 * ‖K (arc t) z‖ * ‖waveDeriv l (arc t) x‖ ≤
          (C1 / 2) * Real.exp (-2 * x) := by
        have ha : 2 * ‖K (arc t) z‖ ≤ 2 * (CK * (Cth * (arc t).im ^ (l + 2))) :=
          mul_le_mul_of_nonneg_left (hK1.trans (mul_le_mul_of_nonneg_left hth1 hCK.le)) zero_le_two
        have hb := mul_le_mul ha hwt (norm_nonneg _) (by positivity)
        refine hb.trans_eq ?_
        dsimp only [C1]; field_simp [pow_ne_zero (l + 2) hpos.ne']; ring
      have h2 : (C1 / 2) * Real.exp (-2 * x) ≤ (max C1 (max C2 C3) / 2) * (1 + (z.im ^ (l + 7))⁻¹) * Real.exp (-2 * x) := by
        have hle1 : C1 / 2 ≤ max C1 (max C2 C3) / 2 := div_le_div_of_nonneg_right (le_max_left _ _) zero_le_two
        have hle2 : (1 : ℝ) ≤ 1 + (z.im ^ (l + 7))⁻¹ := by linarith [show (0 : ℝ) ≤ (z.im ^ (l + 7))⁻¹ by positivity]
        have hmax_nn : 0 ≤ max C1 (max C2 C3) / 2 := le_trans (by dsimp only [C1]; positivity) hle1
        calc (C1 / 2) * Real.exp (-2 * x) = (C1 / 2) * 1 * Real.exp (-2 * x) := by ring
          _ ≤ (max C1 (max C2 C3) / 2) * (1 + (z.im ^ (l + 7))⁻¹) * Real.exp (-2 * x) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hle1 hle2 zero_le_one hmax_nn) (Real.exp_pos _).le
      exact h1.trans h2
    · obtain ⟨hK_all, hK_sm⟩ := hK_cc hlo him1 (arc_cone ht)
      have hzim_lt1 : z.im ≤ 1 := by linarith
      have hinv_mono : (z.im ^ 2)⁻¹ ≤ (z.im ^ (l + 7))⁻¹ := by
        refine inv_anti₀ (pow_pos hz.2.2 _) ?_
        exact pow_le_pow_of_le_one hz.2.2.le hzim_lt1 (by omega)
      rcases le_or_gt (arc t).im (z.im / 4) with hsm | hbg
      · have hK2 := hK_sm hsm
        have hexp := exp_neg_inv_le_pow (3 * π / 16) (by positivity) m hpos
        have harg : -(3 * π / 16) / (arc t).im = -3 * π / (16 * (arc t).im) := by ring
        rw [harg] at hexp
        have hdiv_arg : (arc t).im / (3 * π / 16) = (16 / (3 * π)) * (arc t).im := by field_simp [Real.pi_pos.ne']
        rw [hdiv_arg, mul_pow] at hexp
        have h1 : 2 * ‖K (arc t) z‖ * ‖waveDeriv l (arc t) x‖ ≤
            (C2 / 2) * (z.im ^ 2)⁻¹ * Real.exp (-2 * x) := by
          have ha : 2 * ‖K (arc t) z‖ ≤ 2 * (CK * (z.im ^ 2)⁻¹ * ((arc t).im ^ 3)⁻¹ *
              ((m.factorial : ℝ) * ((16 / (3 * π)) ^ m * (arc t).im ^ m))) :=
            mul_le_mul_of_nonneg_left (hK2.trans (mul_le_mul_of_nonneg_left hexp (by positivity))) zero_le_two
          have hb := mul_le_mul ha hwt (norm_nonneg _) (by positivity)
          refine hb.trans_eq ?_
          have hm_eq : (arc t).im ^ m = (arc t).im ^ 3 * (arc t).im ^ (l + 2) := by
            dsimp only [m]; rw [← pow_add]; congr 1; omega
          rw [hm_eq]; dsimp only [C2]
          field_simp [pow_ne_zero 3 hpos.ne', pow_ne_zero (l + 2) hpos.ne']; ring
        have h2 : (C2 / 2) * (z.im ^ 2)⁻¹ * Real.exp (-2 * x) ≤
            (max C1 (max C2 C3) / 2) * (1 + (z.im ^ (l + 7))⁻¹) * Real.exp (-2 * x) := by
          have hle1 : C2 / 2 ≤ max C1 (max C2 C3) / 2 :=
            div_le_div_of_nonneg_right ((le_max_left C2 C3).trans (le_max_right _ _)) zero_le_two
          have hle2 : (z.im ^ 2)⁻¹ ≤ 1 + (z.im ^ (l + 7))⁻¹ := by linarith
          gcongr
        exact h1.trans h2
      · have hinv_t : ((arc t).im)⁻¹ ≤ 4 * z.im⁻¹ := by
          have h1 : (arc t).im⁻¹ ≤ (z.im / 4)⁻¹ := inv_anti₀ (by positivity) hbg.le
          rwa [inv_div, div_eq_mul_inv] at h1
        have h1 : 2 * ‖K (arc t) z‖ * ‖waveDeriv l (arc t) x‖ ≤
            (C3 / 2) * (z.im ^ (l + 7))⁻¹ * Real.exp (-2 * x) := by
          have hp3 : ((arc t).im ^ 3)⁻¹ ≤ (4 * z.im⁻¹) ^ 3 := by
            rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) hinv_t 3
          have hpl2 : ((arc t).im ^ (l + 2))⁻¹ ≤ (4 * z.im⁻¹) ^ (l + 2) := by
            rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) hinv_t (l + 2)
          have ha : 2 * ‖K (arc t) z‖ ≤ 2 * (CK * (z.im ^ 2)⁻¹ * (4 * z.im⁻¹) ^ 3) :=
            mul_le_mul_of_nonneg_left (hK_all.trans (mul_le_mul_of_nonneg_left hp3 (by positivity))) zero_le_two
          have hb : ‖waveDeriv l (arc t) x‖ ≤ Cw * (4 * z.im⁻¹) ^ (l + 2) * Real.exp (-2 * x) :=
            hwt.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpl2 hCw.le) (Real.exp_pos _).le)
          refine (mul_le_mul ha hb (norm_nonneg _) (by positivity)).trans_eq ?_
          simp only [mul_pow, inv_pow]
          have hpow4 : (4 : ℝ) ^ 3 * (4 : ℝ) ^ (l + 2) = 4 ^ (l + 5) := by
            rw [← pow_add]; congr 1; omega
          have hpowz : (z.im ^ 2)⁻¹ * (z.im ^ 3)⁻¹ * (z.im ^ (l + 2))⁻¹ = (z.im ^ (l + 7))⁻¹ := by
            rw [← mul_inv, ← mul_inv, ← pow_add, ← pow_add]; congr 2; omega
          dsimp only [C3]
          calc 2 * (CK * (z.im ^ 2)⁻¹ * (4 ^ 3 * (z.im ^ 3)⁻¹)) * (Cw * (4 ^ (l + 2) * (z.im ^ (l + 2))⁻¹) * Real.exp (-2 * x))
              = 2 * CK * Cw * (4 ^ 3 * 4 ^ (l + 2)) * ((z.im ^ 2)⁻¹ * (z.im ^ 3)⁻¹ * (z.im ^ (l + 2))⁻¹) * Real.exp (-2 * x) := by ring
            _ = (4 * CK * Cw * 4 ^ (l + 5) / 2) * (z.im ^ (l + 7))⁻¹ * Real.exp (-2 * x) := by rw [hpow4, hpowz]; ring
        have h2 : (C3 / 2) * (z.im ^ (l + 7))⁻¹ * Real.exp (-2 * x) ≤
            (max C1 (max C2 C3) / 2) * (1 + (z.im ^ (l + 7))⁻¹) * Real.exp (-2 * x) := by
          have hle1 : C3 / 2 ≤ max C1 (max C2 C3) / 2 :=
            div_le_div_of_nonneg_right ((le_max_right C2 C3).trans (le_max_right _ _)) zero_le_two
          have hle2 : (z.im ^ (l + 7))⁻¹ ≤ 1 + (z.im ^ (l + 7))⁻¹ := by linarith
          gcongr
        exact h1.trans h2
  unfold A_ker
  have hbd := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := Set.Ioo (-1 : ℝ) 1) measure_Ioo_lt_top hpoint
  rw [Real.volume_real_Ioo, show max ((1 : ℝ) - (-1)) 0 = 2 by norm_num] at hbd
  refine hbd.trans_eq ?_; ring

set_option maxHeartbeats 800000 in
lemma B_ker_inFund_bound (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, inFund z → 0 ≤ (hMod z).re → ∀ x : ℝ, 0 ≤ x →
      ‖B_ker l z x‖ ≤ C * (1 + (z.im ^ (l + 7))⁻¹) * Real.exp (-2 * x) := by
  obtain ⟨CK, hCK, hKbd⟩ := K_bound_general
  obtain ⟨Cw, hCw, hwb⟩ := waveDeriv_bound 2 l (by norm_num)
  obtain ⟨Cth, hCth, hth_dec⟩ := theta_cone_superdecay (l + 2)
  let m : ℕ := l + 5
  let Cr : ℝ := 2 * Cw * (7 / 3) ^ l * (4 / 3) ^ 2 + 2 * Cw * 2 ^ l
  let C1 : ℝ := 2 * CK * Cth * Cw * 2 ^ l
  let C2 : ℝ := 2 * CK * Cw * 2 ^ l * (m.factorial : ℝ) * (16 / (3 * π)) ^ m
  let C3 : ℝ := 2 * CK * Cw * 2 ^ l * 4 ^ (l + 5)
  let C4 : ℝ := 16 * CK * Cw * 2 ^ l
  let Ctot : ℝ := Cr + max C1 (max C2 C3) + C4
  refine ⟨Ctot, by positivity, fun z hz hre x hx => ?_⟩
  have hz_im : 0 < z.im := hz.2.2
  have hexp_x : Real.exp ((1 / 2 - 2 * ((2 : ℕ) : ℝ)) * x) ≤ Real.exp (-2 * x) :=
    Real.exp_le_exp.mpr (by push_cast; linarith)
  have hres_bd : ‖2 * waveDeriv l z x‖ ≤ Cr * (1 + (z.im ^ (l + 7))⁻¹) * Real.exp (-2 * x) := by
    rw [norm_mul, Complex.norm_ofNat]
    have hw := hwb z hz.2.2 x
    rcases le_or_gt (3 / 4 : ℝ) z.im with hhi | hlo
    · have hnz : ‖z‖ ≤ 7 / 3 * z.im := by
        have h1 := Complex.norm_le_abs_re_add_abs_im z
        rw [abs_of_pos hz.2.2] at h1; linarith [hz.1]
      have hrat : ‖z‖ / z.im ≤ 7 / 3 := by rw [div_le_iff₀ hz.2.2]; exact hnz
      have hinv : (z.im ^ 2)⁻¹ ≤ (4 / 3) ^ 2 := by
        rw [← inv_pow]
        have h1 : z.im⁻¹ ≤ 4 / 3 := by
          have := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) hhi; norm_num at this; exact this
        exact pow_le_pow_left₀ (by positivity) h1 2
      have h1 : 2 * ‖waveDeriv l z x‖ ≤ 2 * Cw * (7 / 3) ^ l * (4 / 3) ^ 2 * Real.exp (-2 * x) := by
        have hw' : ‖waveDeriv l z x‖ ≤ Cw * (7 / 3) ^ l * (4 / 3) ^ 2 * Real.exp (-2 * x) := by
          have hp1 : (‖z‖ / z.im) ^ l ≤ (7 / 3) ^ l := pow_le_pow_left₀ (by positivity) hrat l
          have hm1 : Cw * (‖z‖ / z.im) ^ l * (z.im ^ 2)⁻¹ ≤ Cw * (7 / 3) ^ l * (4 / 3) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hp1 hCw.le) hinv (by positivity) (by positivity)
          exact hw.trans (mul_le_mul hm1 hexp_x (Real.exp_pos _).le (by positivity))
        linarith
      have h2 : 2 * Cw * (7 / 3) ^ l * (4 / 3) ^ 2 ≤ Cr := by dsimp only [Cr]; linarith [show (0 : ℝ) ≤ 2 * Cw * 2 ^ l by positivity]
      have hCr_nn : 0 ≤ Cr := by dsimp only [Cr]; positivity
      have h3 : (1 : ℝ) ≤ 1 + (z.im ^ (l + 7))⁻¹ := by linarith [show (0 : ℝ) ≤ (z.im ^ (l + 7))⁻¹ by positivity]
      have h4 : 2 * Cw * (7 / 3) ^ l * (4 / 3) ^ 2 ≤ Cr * (1 + (z.im ^ (l + 7))⁻¹) :=
        calc 2 * Cw * (7 / 3) ^ l * (4 / 3) ^ 2 ≤ Cr := h2
          _ = Cr * 1 := (mul_one _).symm
          _ ≤ Cr * (1 + (z.im ^ (l + 7))⁻¹) := mul_le_mul_of_nonneg_left h3 hCr_nn
      exact h1.trans (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le)
    · have hz_im : 0 < z.im := hz.2.2
      have hCr_nn : 0 ≤ Cr := by dsimp only [Cr]; positivity
      have hnz : ‖z‖ ≤ 2 := by
        have h1 := Complex.norm_le_abs_re_add_abs_im z
        rw [abs_of_pos hz_im] at h1; linarith [hz.1]
      have hrat : ‖z‖ / z.im ≤ 2 / z.im := div_le_div_of_nonneg_right hnz hz_im.le
      have hinv_mono : (z.im ^ (l + 2))⁻¹ ≤ (z.im ^ (l + 7))⁻¹ := by
        refine inv_anti₀ (pow_pos hz_im _) (pow_le_pow_of_le_one hz_im.le (by linarith) (by omega))
      have h1 : 2 * ‖waveDeriv l z x‖ ≤ 2 * Cw * 2 ^ l * (z.im ^ (l + 7))⁻¹ * Real.exp (-2 * x) := by
        have hp1 : (‖z‖ / z.im) ^ l ≤ (2 / z.im) ^ l := pow_le_pow_left₀ (by positivity) hrat l
        have hw' : ‖waveDeriv l z x‖ ≤ Cw * (2 / z.im) ^ l * (z.im ^ 2)⁻¹ * Real.exp (-2 * x) :=
          hw.trans (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp1 hCw.le) (by positivity))
            hexp_x (Real.exp_pos _).le (by positivity))
        have heq : Cw * (2 / z.im) ^ l * (z.im ^ 2)⁻¹ = Cw * 2 ^ l * (z.im ^ (l + 2))⁻¹ := by
          rw [div_pow, pow_add, mul_inv]; field_simp [pow_ne_zero l hz_im.ne', pow_ne_zero 2 hz_im.ne']
        rw [heq] at hw'
        have hw'' : ‖waveDeriv l z x‖ ≤ Cw * 2 ^ l * (z.im ^ (l + 7))⁻¹ * Real.exp (-2 * x) :=
          hw'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_mono (by positivity)) (Real.exp_pos _).le)
        linarith
      have h2 : 2 * Cw * 2 ^ l ≤ Cr := by
        dsimp only [Cr]; linarith [show (0 : ℝ) ≤ 2 * Cw * (7 / 3) ^ l * (4 / 3) ^ 2 by positivity]
      have h3 : (z.im ^ (l + 7))⁻¹ ≤ 1 + (z.im ^ (l + 7))⁻¹ := by linarith
      have h4 : 2 * Cw * 2 ^ l * (z.im ^ (l + 7))⁻¹ ≤ Cr * (1 + (z.im ^ (l + 7))⁻¹) :=
        mul_le_mul h2 h3 (by positivity) hCr_nn
      exact h1.trans (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le)
  let F : ℝ → ℂ := fun s => K (1 + Complex.I * (s : ℂ)) z *
    (waveDeriv l (1 + Complex.I * (s : ℂ)) x - waveDeriv l (-1 + Complex.I * (s : ℂ)) x)
  let dom : ℝ → ℝ := fun s =>
    if s ≤ 1 then max C1 (max C2 C3) * (1 + (z.im ^ (l + 7))⁻¹) * Real.exp (-2 * x)
    else C4 * (1 + (z.im ^ (l + 7))⁻¹) * Real.exp (-2 * x) * (s ^ 2)⁻¹
  have hF_bd : ∀ s ∈ Set.Ioi (0 : ℝ), ‖F s‖ ≤ dom s := by
    intro s (hs : 0 < s)
    have hv_h := hMod_vert_neg_real hs
    have hopp : (hMod (1 + Complex.I * (s : ℂ))).re * (hMod z).re ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hv_h.2.le hre
    obtain ⟨hK_hi, hK_ch, hK_cc⟩ := hKbd z (1 + Complex.I * (s : ℂ)) hz (by simp; exact hs) hv_h.1 hopp
    have hn1 : ‖(1 : ℂ) + Complex.I * (s : ℂ)‖ ≤ 1 + s := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    have hn2 : ‖(-1 : ℂ) + Complex.I * (s : ℂ)‖ ≤ 1 + s := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    have hw1 := hwb (1 + Complex.I * (s : ℂ)) (by simp; exact hs) x
    have hw2 := hwb (-1 + Complex.I * (s : ℂ)) (by simp; exact hs) x
    have him1 : ((1 : ℂ) + Complex.I * (s : ℂ)).im = s := by simp
    have him2 : ((-1 : ℂ) + Complex.I * (s : ℂ)).im = s := by simp
    rw [him1] at hw1; rw [him2] at hw2
    dsimp only [F, dom]
    rw [norm_mul]
    split_ifs with hs1
    · have hrat1 : ‖(1 : ℂ) + Complex.I * (s : ℂ)‖ / s ≤ 2 / s := div_le_div_of_nonneg_right (by linarith) hs.le
      have hrat2 : ‖(-1 : ℂ) + Complex.I * (s : ℂ)‖ / s ≤ 2 / s := div_le_div_of_nonneg_right (by linarith) hs.le
      have hwd : ‖waveDeriv l (1 + Complex.I * (s : ℂ)) x - waveDeriv l (-1 + Complex.I * (s : ℂ)) x‖ ≤
          2 * Cw * 2 ^ l * (s ^ (l + 2))⁻¹ * Real.exp (-2 * x) := by
        refine (norm_sub_le _ _).trans ?_
        have ha : ‖waveDeriv l (1 + Complex.I * (s : ℂ)) x‖ ≤ Cw * 2 ^ l * (s ^ (l + 2))⁻¹ * Real.exp (-2 * x) := by
          have hp := pow_le_pow_left₀ (by positivity) hrat1 l
          have h1 := hw1.trans (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hCw.le) (by positivity))
            hexp_x (Real.exp_pos _).le (by positivity))
          refine h1.trans_eq ?_
          rw [div_pow, pow_add, mul_inv]; field_simp [pow_ne_zero l hs.ne', pow_ne_zero 2 hs.ne']
        have hb : ‖waveDeriv l (-1 + Complex.I * (s : ℂ)) x‖ ≤ Cw * 2 ^ l * (s ^ (l + 2))⁻¹ * Real.exp (-2 * x) := by
          have hp := pow_le_pow_left₀ (by positivity) hrat2 l
          have h1 := hw2.trans (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hCw.le) (by positivity))
            hexp_x (Real.exp_pos _).le (by positivity))
          refine h1.trans_eq ?_
          rw [div_pow, pow_add, mul_inv]; field_simp [pow_ne_zero l hs.ne', pow_ne_zero 2 hs.ne']
        linarith
      rcases le_or_gt (3 / 4 : ℝ) z.im with hhi | hlo
      · have hK1 := hK_hi hhi
        have hth1 := hth_dec (1 + Complex.I * (s : ℂ)) (by simp; exact hs) (by simp; exact hs1) (Or.inl (by simp [hs.le]))
        rw [him1] at hth1
        have h1 : ‖K (1 + Complex.I * (s : ℂ)) z‖ *
            ‖waveDeriv l (1 + Complex.I * (s : ℂ)) x - waveDeriv l (-1 + Complex.I * (s : ℂ)) x‖ ≤
            C1 * Real.exp (-2 * x) := by
          calc _ ≤ (CK * (Cth * s ^ (l + 2))) * (2 * Cw * 2 ^ l * (s ^ (l + 2))⁻¹ * Real.exp (-2 * x)) := by
                exact mul_le_mul (hK1.trans (mul_le_mul_of_nonneg_left hth1 hCK.le)) hwd (norm_nonneg _) (by positivity)
            _ = C1 * Real.exp (-2 * x) := by
                dsimp only [C1]; field_simp [pow_ne_zero (l + 2) hs.ne']
        have hle1 : C1 ≤ max C1 (max C2 C3) := le_max_left _ _
        have hle2 : (1 : ℝ) ≤ 1 + (z.im ^ (l + 7))⁻¹ := by linarith [show (0 : ℝ) ≤ (z.im ^ (l + 7))⁻¹ by positivity]
        have hmax_nn : 0 ≤ max C1 (max C2 C3) := le_trans (by dsimp only [C1]; positivity) hle1
        calc _ ≤ C1 * 1 * Real.exp (-2 * x) := by linarith
          _ ≤ max C1 (max C2 C3) * (1 + (z.im ^ (l + 7))⁻¹) * Real.exp (-2 * x) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hle1 hle2 zero_le_one hmax_nn) (Real.exp_pos _).le
      · obtain ⟨hK_all, hK_sm⟩ := hK_cc hlo (by simp; exact hs1) (Or.inl (by simp [hs.le]))
        rw [him1] at hK_all hK_sm
        have hinv_mono : (z.im ^ 2)⁻¹ ≤ (z.im ^ (l + 7))⁻¹ :=
          inv_anti₀ (pow_pos hz.2.2 _) (pow_le_pow_of_le_one hz.2.2.le (by linarith) (by omega))
        rcases le_or_gt s (z.im / 4) with hsm | hbg
        · have hK2 := hK_sm hsm
          have hexp := exp_neg_inv_le_pow (3 * π / 16) (by positivity) m hs
          have harg : -(3 * π / 16) / s = -3 * π / (16 * s) := by ring
          rw [harg] at hexp
          have hdiv_arg : s / (3 * π / 16) = (16 / (3 * π)) * s := by field_simp [Real.pi_pos.ne']
          rw [hdiv_arg, mul_pow] at hexp
          have h1 : ‖K (1 + Complex.I * (s : ℂ)) z‖ *
              ‖waveDeriv l (1 + Complex.I * (s : ℂ)) x - waveDeriv l (-1 + Complex.I * (s : ℂ)) x‖ ≤
              C2 * (z.im ^ 2)⁻¹ * Real.exp (-2 * x) := by
            have hKa := hK2.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
            refine (mul_le_mul hKa hwd (norm_nonneg _) (by positivity)).trans_eq ?_
            have hm_eq : s ^ m = s ^ 3 * s ^ (l + 2) := by
              dsimp only [m]; rw [← pow_add]; congr 1; omega
            rw [hm_eq]; dsimp only [C2]
            field_simp [pow_ne_zero 3 hs.ne', pow_ne_zero (l + 2) hs.ne']
          have hle1 : C2 ≤ max C1 (max C2 C3) := (le_max_left C2 C3).trans (le_max_right _ _)
          have hle2 : (z.im ^ 2)⁻¹ ≤ 1 + (z.im ^ (l + 7))⁻¹ := by linarith
          exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul hle1 hle2 (by positivity) (by positivity)) (Real.exp_pos _).le)
        · have hinv_s : s⁻¹ ≤ 4 * z.im⁻¹ := by
            have h1 : s⁻¹ ≤ (z.im / 4)⁻¹ := inv_anti₀ (by positivity) hbg.le
            rwa [inv_div, div_eq_mul_inv] at h1
          have hp3 : (s ^ 3)⁻¹ ≤ (4 * z.im⁻¹) ^ 3 := by rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) hinv_s 3
          have hpl2 : (s ^ (l + 2))⁻¹ ≤ (4 * z.im⁻¹) ^ (l + 2) := by
            rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) hinv_s (l + 2)
          have h1 : ‖K (1 + Complex.I * (s : ℂ)) z‖ *
              ‖waveDeriv l (1 + Complex.I * (s : ℂ)) x - waveDeriv l (-1 + Complex.I * (s : ℂ)) x‖ ≤
              C3 * (z.im ^ (l + 7))⁻¹ * Real.exp (-2 * x) := by
            have hKa := hK_all.trans (mul_le_mul_of_nonneg_left hp3 (by positivity))
            have hwb' := hwd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpl2 (by positivity)) (Real.exp_pos _).le)
            refine (mul_le_mul hKa hwb' (norm_nonneg _) (by positivity)).trans_eq ?_
            simp only [mul_pow, inv_pow]
            have hpow4 : (4 : ℝ) ^ 3 * (4 : ℝ) ^ (l + 2) = 4 ^ (l + 5) := by
              rw [← pow_add]; congr 1; omega
            have hpowz : (z.im ^ 2)⁻¹ * (z.im ^ 3)⁻¹ * (z.im ^ (l + 2))⁻¹ = (z.im ^ (l + 7))⁻¹ := by
              rw [← mul_inv, ← mul_inv, ← pow_add, ← pow_add]; congr 2; omega
            dsimp only [C3]
            calc (CK * (z.im ^ 2)⁻¹ * (4 ^ 3 * (z.im ^ 3)⁻¹)) * (2 * Cw * 2 ^ l * (4 ^ (l + 2) * (z.im ^ (l + 2))⁻¹) * Real.exp (-2 * x))
                = 2 * CK * Cw * 2 ^ l * (4 ^ 3 * 4 ^ (l + 2)) * ((z.im ^ 2)⁻¹ * (z.im ^ 3)⁻¹ * (z.im ^ (l + 2))⁻¹) * Real.exp (-2 * x) := by ring
              _ = 2 * CK * Cw * 2 ^ l * 4 ^ (l + 5) * (z.im ^ (l + 7))⁻¹ * Real.exp (-2 * x) := by rw [hpow4, hpowz]
          have hle1 : C3 ≤ max C1 (max C2 C3) := (le_max_right C2 C3).trans (le_max_right _ _)
          have hle2 : (z.im ^ (l + 7))⁻¹ ≤ 1 + (z.im ^ (l + 7))⁻¹ := by linarith
          exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul hle1 hle2 (by positivity) (by positivity)) (Real.exp_pos _).le)
    · push Not at hs1
      have hrat1 : ‖(1 : ℂ) + Complex.I * (s : ℂ)‖ / s ≤ 2 := by rw [div_le_iff₀ hs]; linarith
      have hrat2 : ‖(-1 : ℂ) + Complex.I * (s : ℂ)‖ / s ≤ 2 := by rw [div_le_iff₀ hs]; linarith
      have hwd : ‖waveDeriv l (1 + Complex.I * (s : ℂ)) x - waveDeriv l (-1 + Complex.I * (s : ℂ)) x‖ ≤
          2 * Cw * 2 ^ l * (s ^ 2)⁻¹ * Real.exp (-2 * x) := by
        refine (norm_sub_le _ _).trans ?_
        have ha : ‖waveDeriv l (1 + Complex.I * (s : ℂ)) x‖ ≤ Cw * 2 ^ l * (s ^ 2)⁻¹ * Real.exp (-2 * x) :=
          hw1.trans (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrat1 l) hCw.le) (by positivity))
            hexp_x (Real.exp_pos _).le (by positivity))
        have hb : ‖waveDeriv l (-1 + Complex.I * (s : ℂ)) x‖ ≤ Cw * 2 ^ l * (s ^ 2)⁻¹ * Real.exp (-2 * x) :=
          hw2.trans (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrat2 l) hCw.le) (by positivity))
            hexp_x (Real.exp_pos _).le (by positivity))
        linarith
      have hK_bd : ‖K (1 + Complex.I * (s : ℂ)) z‖ ≤ 8 * CK * (1 + (z.im ^ (l + 7))⁻¹) := by
        rcases le_or_gt (3 / 4 : ℝ) z.im with hhi | hlo
        · have hth : ‖jacobiTheta (1 + Complex.I * (s : ℂ))‖ ^ 3 ≤ 8 := by
            have h := (theta_high_bounds (w := 1 + Complex.I * (s : ℂ)) (by simp; linarith)).2
            calc _ ≤ 2 ^ 3 := pow_le_pow_left₀ (norm_nonneg _) h 3
              _ = 8 := by norm_num
          have h1 := (hK_hi hhi).trans (mul_le_mul_of_nonneg_left hth hCK.le)
          have h2 : (1 : ℝ) ≤ 1 + (z.im ^ (l + 7))⁻¹ := by linarith [show (0 : ℝ) ≤ (z.im ^ (l + 7))⁻¹ by positivity]
          nlinarith
        · have h1 := hK_ch hlo (by simp; linarith)
          have hexp1 : Real.exp (-3 * π * (1 + Complex.I * (s : ℂ)).im / 8) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by rw [him1]; nlinarith [Real.pi_pos])
          have hinv_mono : (z.im ^ 2)⁻¹ ≤ (z.im ^ (l + 7))⁻¹ :=
            inv_anti₀ (pow_pos hz.2.2 _) (pow_le_pow_of_le_one hz.2.2.le (by linarith) (by omega))
          have h2 : ‖K (1 + Complex.I * (s : ℂ)) z‖ ≤ CK * (z.im ^ (l + 7))⁻¹ := by
            calc _ ≤ CK * (z.im ^ 2)⁻¹ * 1 := h1.trans (by gcongr)
              _ ≤ CK * (z.im ^ (l + 7))⁻¹ := by rw [mul_one]; gcongr
          have h3 : (z.im ^ (l + 7))⁻¹ ≤ 1 + (z.im ^ (l + 7))⁻¹ := by linarith
          have hzinv_nn : 0 ≤ (z.im ^ (l + 7))⁻¹ := by positivity
          nlinarith
      calc ‖K (1 + Complex.I * (s : ℂ)) z‖ *
            ‖waveDeriv l (1 + Complex.I * (s : ℂ)) x - waveDeriv l (-1 + Complex.I * (s : ℂ)) x‖
          ≤ (8 * CK * (1 + (z.im ^ (l + 7))⁻¹)) * (2 * Cw * 2 ^ l * (s ^ 2)⁻¹ * Real.exp (-2 * x)) :=
            mul_le_mul hK_bd hwd (norm_nonneg _) (by positivity)
        _ = C4 * (1 + (z.im ^ (l + 7))⁻¹) * Real.exp (-2 * x) * (s ^ 2)⁻¹ := by dsimp only [C4]; ring
  have hdom_int : IntegrableOn dom (Set.Ioi (0 : ℝ)) := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hunion]
    refine IntegrableOn.union ?_ ?_
    · exact IntegrableOn.congr_fun
        (integrableOn_const (C := max C1 (max C2 C3) * (1 + (z.im ^ (l + 7))⁻¹) * Real.exp (-2 * x)) measure_Ioc_lt_top.ne)
        (fun s hs => by simp [dom, hs.2]) measurableSet_Ioc
    · have hpow : IntegrableOn (fun s : ℝ => s ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
      have hpow2 : IntegrableOn (fun s : ℝ => C4 * (1 + (z.im ^ (l + 7))⁻¹) * Real.exp (-2 * x) * (s ^ 2)⁻¹) (Set.Ioi (1 : ℝ)) := by
        refine IntegrableOn.congr_fun (hpow.const_mul (C4 * (1 + (z.im ^ (l + 7))⁻¹) * Real.exp (-2 * x))) (fun s (hs : 1 < s) => ?_) measurableSet_Ioi
        have hs_pos : 0 < s := by linarith
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs_pos.le, Real.rpow_natCast]
      exact IntegrableOn.congr_fun hpow2 (fun s hs => by simp [dom, not_le.mpr (Set.mem_Ioi.mp hs)]) measurableSet_Ioi
  have hdom_eval : (∫ s : ℝ in Set.Ioi (0 : ℝ), dom s) =
      (max C1 (max C2 C3) + C4) * (1 + (z.im ^ (l + 7))⁻¹) * Real.exp (-2 * x) := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) :=
      Set.disjoint_left.mpr fun s hs1 hs2 => not_lt.mpr hs1.2 hs2
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (hdom_int.mono_set (Set.Ioc_subset_Ioi_self)) (hdom_int.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
    have hi1 : (∫ s : ℝ in Set.Ioc (0 : ℝ) 1, dom s) =
        max C1 (max C2 C3) * (1 + (z.im ^ (l + 7))⁻¹) * Real.exp (-2 * x) := by
      have hc : (∫ s : ℝ in Set.Ioc (0 : ℝ) 1, dom s) =
          ∫ _ : ℝ in Set.Ioc (0 : ℝ) 1, (max C1 (max C2 C3) * (1 + (z.im ^ (l + 7))⁻¹) * Real.exp (-2 * x)) :=
        setIntegral_congr_fun measurableSet_Ioc fun s hs => by simp [dom, hs.2]
      rw [hc, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc]
      norm_num
    have hi2 : (∫ s : ℝ in Set.Ioi (1 : ℝ), dom s) =
        C4 * (1 + (z.im ^ (l + 7))⁻¹) * Real.exp (-2 * x) := by
      have hc : (∫ s : ℝ in Set.Ioi (1 : ℝ), dom s) =
          C4 * (1 + (z.im ^ (l + 7))⁻¹) * Real.exp (-2 * x) * ∫ s : ℝ in Set.Ioi (1 : ℝ), s ^ (-2 : ℝ) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 1 < s) => ?_
        have hs_pos : 0 < s := by linarith
        simp only [dom, not_le.mpr hs, ↓reduceIte]
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs_pos.le, Real.rpow_natCast]
      rw [hc, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
      norm_num
    rw [hi1, hi2]; ring
  have hJ_bd : ‖J_ker l z x‖ ≤ (max C1 (max C2 C3) + C4) * (1 + (z.im ^ (l + 7))⁻¹) * Real.exp (-2 * x) := by
    unfold J_ker
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    have hle := norm_integral_le_integral_norm (μ := volume.restrict (Set.Ioi (0 : ℝ))) F
    have hle2 : (∫ s : ℝ in Set.Ioi (0 : ℝ), ‖F s‖) ≤ ∫ s : ℝ in Set.Ioi (0 : ℝ), dom s := by
      have hF_meas : AEStronglyMeasurable F (volume.restrict (Set.Ioi (0 : ℝ))) := by
        have hcont : ContinuousOn F (Set.Ioi (0 : ℝ)) := by
          intro s (hs : 0 < s)
          have him1 : 0 < (1 + Complex.I * (s : ℂ)).im := by simp; exact hs
          have him2 : 0 < (-1 + Complex.I * (s : ℂ)).im := by simp; exact hs
          have hne : hMod (1 + Complex.I * (s : ℂ)) - hMod z ≠ 0 := by
            intro h0
            have h1 := congrArg Complex.re h0
            rw [Complex.sub_re, Complex.zero_re] at h1
            linarith [(hMod_vert_neg_real hs).2]
          have hthz : jacobiTheta z ≠ 0 := theta_ne_zero_of_inFund hz
          have hc1 : ContinuousAt (fun u : ℝ => (1 : ℂ) + Complex.I * (u : ℂ)) s := by fun_prop
          have hc2 : ContinuousAt (fun u : ℝ => (-1 : ℂ) + Complex.I * (u : ℂ)) s := by fun_prop
          have hK_c : ContinuousAt (fun u : ℝ => K (1 + Complex.I * (u : ℂ)) z) s := by
            unfold K
            exact (((((continuousAt_jacobiTheta him1).comp (f := fun u : ℝ => (1 : ℂ) + Complex.I * (u : ℂ)) hc1).pow 3).div continuousAt_const
              (pow_ne_zero 3 hthz)).mul continuousAt_const).div
              (((hMod_diff him1).continuousAt.comp (f := fun u : ℝ => (1 : ℂ) + Complex.I * (u : ℂ)) hc1).sub continuousAt_const) hne
          exact (hK_c.mul (((waveDeriv_diff_z l him1 x).continuousAt.comp (f := fun u : ℝ => (1 : ℂ) + Complex.I * (u : ℂ)) hc1).sub
            ((waveDeriv_diff_z l him2 x).continuousAt.comp (f := fun u : ℝ => (-1 : ℂ) + Complex.I * (u : ℂ)) hc2))).continuousWithinAt
        exact hcont.aestronglyMeasurable measurableSet_Ioi
      have hF_int : IntegrableOn F (Set.Ioi (0 : ℝ)) :=
        hdom_int.mono' hF_meas (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs; exact hF_bd s hs)
      exact setIntegral_mono_on hF_int.norm hdom_int measurableSet_Ioi hF_bd
    exact hle.trans (hle2.trans_eq hdom_eval)
  unfold B_ker
  refine (norm_add_le _ _).trans ?_
  calc ‖2 * waveDeriv l z x‖ + ‖J_ker l z x‖
      ≤ Cr * (1 + (z.im ^ (l + 7))⁻¹) * Real.exp (-2 * x) +
          (max C1 (max C2 C3) + C4) * (1 + (z.im ^ (l + 7))⁻¹) * Real.exp (-2 * x) := add_le_add hres_bd hJ_bd
    _ = Ctot * (1 + (z.im ^ (l + 7))⁻¹) * Real.exp (-2 * x) := by dsimp only [Ctot]; ring

def latticeFinset (z : ℂ) : Finset (ℤ × ℤ) :=
  let C : ℤ := (Nat.ceil (1 / z.im) : ℤ) + 1
  let D : ℤ := (Nat.ceil (1 + (C : ℝ) * |z.re|) : ℤ) + 1
  (Finset.Icc (-C) C ×ˢ Finset.Icc (-D) D).filter (fun p => ‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ < 1)

def latticeCount (z : ℂ) : ℕ := (latticeFinset z).card

lemma mem_latticeFinset {z : ℂ} (hz : 0 < z.im) {p : ℤ × ℤ} :
    p ∈ latticeFinset z ↔ ‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ < 1 := by
  unfold latticeFinset
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_iff_right_iff_imp]
  intro hlt
  have him : |(p.1 : ℝ)| * z.im < 1 := by
    have h1 := (Complex.abs_im_le_norm ((p.1 : ℂ) * z + (p.2 : ℂ))).trans_lt hlt
    have h2 : ((p.1 : ℂ) * z + (p.2 : ℂ)).im = (p.1 : ℝ) * z.im := by simp
    rw [h2, abs_mul, abs_of_pos hz] at h1
    exact h1
  have hc_lt : |(p.1 : ℝ)| < 1 / z.im := (lt_div_iff₀ hz).mpr him
  have hc_le : |(p.1 : ℝ)| ≤ (Nat.ceil (1 / z.im) : ℝ) + 1 :=
    hc_lt.le.trans (le_trans (Nat.le_ceil _) (by linarith))
  have hc_int : -((Nat.ceil (1 / z.im) : ℤ) + 1) ≤ p.1 ∧ p.1 ≤ (Nat.ceil (1 / z.im) : ℤ) + 1 := by
    have h := abs_le.mp hc_le
    constructor
    · exact Int.cast_le (R := ℝ).mp (by push_cast; linarith [h.1])
    · exact Int.cast_le (R := ℝ).mp (by push_cast; linarith [h.2])
  have hre : |(p.1 : ℝ) * z.re + (p.2 : ℝ)| < 1 := by
    have h1 := (Complex.abs_re_le_norm ((p.1 : ℂ) * z + (p.2 : ℂ))).trans_lt hlt
    have h2 : ((p.1 : ℂ) * z + (p.2 : ℂ)).re = (p.1 : ℝ) * z.re + (p.2 : ℝ) := by simp
    rwa [h2] at h1
  have hd_lt : |(p.2 : ℝ)| < 1 + ((((Nat.ceil (1 / z.im) : ℤ) + 1 : ℤ) : ℝ)) * |z.re| := by
    have htri : |(p.2 : ℝ)| ≤ |(p.1 : ℝ) * z.re + (p.2 : ℝ)| + |(p.1 : ℝ) * z.re| := by
      have h1 := abs_add_le ((p.1 : ℝ) * z.re + (p.2 : ℝ)) (-((p.1 : ℝ) * z.re))
      rw [add_neg_cancel_comm, abs_neg] at h1
      exact h1
    rw [abs_mul] at htri
    have hmul : |(p.1 : ℝ)| * |z.re| ≤ ((((Nat.ceil (1 / z.im) : ℤ) + 1 : ℤ) : ℝ)) * |z.re| := by
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      push_cast; exact hc_le
    linarith
  have hd_le : |(p.2 : ℝ)| ≤ (Nat.ceil (1 + (((Nat.ceil (1 / z.im) : ℤ) + 1 : ℤ) : ℝ) * |z.re|) : ℝ) + 1 :=
    hd_lt.le.trans (le_trans (Nat.le_ceil _) (by linarith))
  have hd_int : -((Nat.ceil (1 + (((Nat.ceil (1 / z.im) : ℤ) + 1 : ℤ) : ℝ) * |z.re|) : ℤ) + 1) ≤ p.2 ∧
      p.2 ≤ (Nat.ceil (1 + (((Nat.ceil (1 / z.im) : ℤ) + 1 : ℤ) : ℝ) * |z.re|) : ℤ) + 1 := by
    have h := abs_le.mp hd_le
    set N₂ : ℕ := Nat.ceil (1 + (((Nat.ceil (1 / z.im) : ℤ) + 1 : ℤ) : ℝ) * |z.re|)
    have h1 : -((N₂ : ℤ) + 1 : ℤ) ≤ p.2 := Int.cast_le (R := ℝ).mp (by push_cast; exact h.1)
    have h2 : p.2 ≤ ((N₂ : ℤ) + 1 : ℤ) := Int.cast_le (R := ℝ).mp (by push_cast; exact h.2)
    exact ⟨h1, h2⟩
  exact ⟨hc_int, hd_int⟩

lemma latticeCount_shift {z : ℂ} (hz : 0 < z.im) (k : ℤ) :
    latticeCount (z + ((2 * k : ℤ) : ℂ)) = latticeCount z := by
  have hz' : 0 < (z + ((2 * k : ℤ) : ℂ)).im := by simp [hz]
  unfold latticeCount
  refine Finset.card_bij (fun p _ => (p.1, p.2 + 2 * k * p.1)) ?_ ?_ ?_
  · intro p hp
    rw [mem_latticeFinset hz'] at hp
    rw [mem_latticeFinset hz]
    have heq : (p.1 : ℂ) * z + ((p.2 + 2 * k * p.1 : ℤ) : ℂ) =
        (p.1 : ℂ) * (z + ((2 * k : ℤ) : ℂ)) + (p.2 : ℂ) := by push_cast; ring
    rwa [heq]
  · intro p _ q _ hpq
    simp only [Prod.mk.injEq] at hpq
    exact Prod.ext hpq.1 (by have h := hpq.2; rw [hpq.1] at h; omega)
  · intro q hq
    rw [mem_latticeFinset hz] at hq
    refine ⟨(q.1, q.2 - 2 * k * q.1), ?_, by ext <;> simp⟩
    rw [mem_latticeFinset hz']
    have heq : (q.1 : ℂ) * (z + ((2 * k : ℤ) : ℂ)) + ((q.2 - 2 * k * q.1 : ℤ) : ℂ) =
        (q.1 : ℂ) * z + (q.2 : ℂ) := by push_cast; ring
    rwa [heq]

lemma latticeCount_inv_lt {z : ℂ} (hz : 0 < z.im) (hn : ‖z‖ < 1) :
    latticeCount (-1 / z) < latticeCount z := by
  have hne : z ≠ 0 := HalfLog.Modular.nz hz
  have hinv_im : 0 < (-1 / z).im := by
    rw [neg_div, one_div z, Complex.neg_im, Complex.inv_im, ← neg_div, neg_neg]
    exact div_pos hz (Complex.normSq_pos.mpr hne)
  unfold latticeCount
  have hinj : (latticeFinset (-1 / z)).image (fun p : ℤ × ℤ => (p.2, -p.1)) ⊂ latticeFinset z := by
    refine Finset.ssubset_iff_of_subset ?_ |>.mpr ?_
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      rw [mem_latticeFinset hinv_im] at hp
      rw [mem_latticeFinset hz]
      have heq : (p.2 : ℂ) * z + ((-p.1 : ℤ) : ℂ) = ((p.1 : ℂ) * (-1 / z) + (p.2 : ℂ)) * z := by
        push_cast; field_simp [hne]; ring
      rw [heq, norm_mul]
      calc ‖(p.1 : ℂ) * (-1 / z) + (p.2 : ℂ)‖ * ‖z‖ < 1 * 1 :=
            mul_lt_mul'' hp hn (norm_nonneg _) (norm_nonneg _)
        _ = 1 := one_mul 1
    · refine ⟨(1, 0), (mem_latticeFinset hz).mpr (by simpa using hn), ?_⟩
      intro hmem
      obtain ⟨p, hp, hpq⟩ := Finset.mem_image.mp hmem
      simp only [Prod.mk.injEq] at hpq
      have hp1 : p.1 = 0 := by omega
      have hp2 : p.2 = 1 := hpq.1
      rw [mem_latticeFinset hinv_im, hp1, hp2] at hp
      simp at hp
  have hcard_lt := Finset.card_lt_card hinj
  have himg_card : ((latticeFinset (-1 / z)).image (fun p : ℤ × ℤ => (p.2, -p.1))).card =
      (latticeFinset (-1 / z)).card := by
    refine Finset.card_image_of_injective _ fun p q hpq => ?_
    simp only [Prod.mk.injEq, neg_inj] at hpq
    exact Prod.ext hpq.2 hpq.1
  omega

lemma latticeCount_le {z : ℂ} (hz : 0 < z.im) (hz1 : z.im ≤ 1) :
    (latticeCount z : ℝ) ≤ 10 / z.im := by
  let M : ℤ := (Nat.floor (1 / z.im) : ℤ)
  have hsub : latticeFinset z ⊆ (Finset.Icc (-M) M).biUnion
      (fun c : ℤ => (Finset.Icc (Int.floor (-(c : ℝ) * z.re) - 1) (Int.floor (-(c : ℝ) * z.re) + 1)).image
        (fun d : ℤ => (c, d))) := by
    intro p hp
    rw [mem_latticeFinset hz] at hp
    have him : |(p.1 : ℝ)| * z.im < 1 := by
      have h1 := (Complex.abs_im_le_norm ((p.1 : ℂ) * z + (p.2 : ℂ))).trans_lt hp
      have h2 : ((p.1 : ℂ) * z + (p.2 : ℂ)).im = (p.1 : ℝ) * z.im := by simp
      rw [h2, abs_mul, abs_of_pos hz] at h1; exact h1
    have hc_lt : |(p.1 : ℝ)| < 1 / z.im := (lt_div_iff₀ hz).mpr him
    have hc_nat : p.1.natAbs ≤ Nat.floor (1 / z.im) := by
      refine Nat.le_floor ?_
      have h1 : (p.1.natAbs : ℝ) = |(p.1 : ℝ)| := by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [h1]; exact hc_lt.le
    have hc_mem : p.1 ∈ Finset.Icc (-M) M := by
      rw [Finset.mem_Icc]
      have h1 : (p.1.natAbs : ℤ) ≤ M := Int.ofNat_le.mpr hc_nat
      rw [Int.natCast_natAbs] at h1
      exact abs_le.mp h1
    have hre : |(p.1 : ℝ) * z.re + (p.2 : ℝ)| < 1 := by
      have h1 := (Complex.abs_re_le_norm ((p.1 : ℂ) * z + (p.2 : ℂ))).trans_lt hp
      have h2 : ((p.1 : ℂ) * z + (p.2 : ℂ)).re = (p.1 : ℝ) * z.re + (p.2 : ℝ) := by simp
      rwa [h2] at h1
    have hre' := abs_lt.mp hre
    have hfl1 : (Int.floor (-(p.1 : ℝ) * z.re) : ℝ) ≤ -(p.1 : ℝ) * z.re := Int.floor_le _
    have hfl2 : -(p.1 : ℝ) * z.re < (Int.floor (-(p.1 : ℝ) * z.re) : ℝ) + 1 := Int.lt_floor_add_one _
    have hd_lo : Int.floor (-(p.1 : ℝ) * z.re) - 1 ≤ p.2 := by
      have h1 : ((Int.floor (-(p.1 : ℝ) * z.re) - 1 : ℤ) : ℝ) < (p.2 : ℝ) := by push_cast; linarith
      exact le_of_lt (by exact_mod_cast h1)
    have hd_hi : p.2 ≤ Int.floor (-(p.1 : ℝ) * z.re) + 1 := by
      have h1 : (p.2 : ℝ) < ((Int.floor (-(p.1 : ℝ) * z.re) + 2 : ℤ) : ℝ) := by push_cast; linarith
      have h2 : p.2 < Int.floor (-(p.1 : ℝ) * z.re) + 2 := by exact_mod_cast h1
      omega
    exact Finset.mem_biUnion.mpr ⟨p.1, hc_mem, Finset.mem_image.mpr ⟨p.2, Finset.mem_Icc.mpr ⟨hd_lo, hd_hi⟩, rfl⟩⟩
  have hcard : (latticeFinset z).card ≤ (Finset.Icc (-M) M).card * 3 := by
    refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
    have hle : ∑ c ∈ Finset.Icc (-M) M,
        ((Finset.Icc (Int.floor (-(c : ℝ) * z.re) - 1) (Int.floor (-(c : ℝ) * z.re) + 1)).image
          (fun d : ℤ => (c, d))).card ≤ ∑ _c ∈ Finset.Icc (-M) M, 3 := by
      refine Finset.sum_le_sum fun c _ => Finset.card_image_le.trans ?_
      rw [Int.card_Icc]; omega
    exact hle.trans (by simp)
  have hM_card : (Finset.Icc (-M) M).card = 2 * Nat.floor (1 / z.im) + 1 := by
    rw [Int.card_Icc]; dsimp only [M]; omega
  rw [hM_card] at hcard
  have hfl : (Nat.floor (1 / z.im) : ℝ) ≤ 1 / z.im := Nat.floor_le (by positivity)
  have hcast : (latticeCount z : ℝ) ≤ (2 * (Nat.floor (1 / z.im) : ℝ) + 1) * 3 := by
    unfold latticeCount; exact_mod_cast hcard
  have h1le : (1 : ℝ) ≤ 1 / z.im := (one_le_div hz).mpr hz1
  have h10 : 10 / z.im = 10 * (1 / z.im) := by ring
  linarith

def shiftInt (z : ℂ) : ℤ := -Int.floor ((z.re + 1) / 2)

def shiftZ (z : ℂ) : ℂ := z + ((2 * shiftInt z : ℤ) : ℂ)

lemma shiftZ_im (z : ℂ) : (shiftZ z).im = z.im := by
  unfold shiftZ; simp

lemma shiftZ_re (z : ℂ) : -1 ≤ (shiftZ z).re ∧ (shiftZ z).re < 1 := by
  unfold shiftZ shiftInt
  have h1 : (Int.floor ((z.re + 1) / 2) : ℝ) ≤ (z.re + 1) / 2 := Int.floor_le _
  have h2 : (z.re + 1) / 2 < (Int.floor ((z.re + 1) / 2) : ℝ) + 1 := Int.lt_floor_add_one _
  have hre : (z + ((2 * -Int.floor ((z.re + 1) / 2) : ℤ) : ℂ)).re =
      z.re - 2 * (Int.floor ((z.re + 1) / 2) : ℝ) := by
    rw [Complex.add_re, Complex.intCast_re]; push_cast; ring
  rw [hre]
  constructor <;> linarith

lemma shiftZ_period (z : ℂ) : shiftZ (2 + z) = shiftZ z := by
  unfold shiftZ shiftInt
  have hre : ((2 + z).re + 1) / 2 = (z.re + 1) / 2 + 1 := by simp; ring
  rw [hre, Int.floor_add_one]
  push_cast; ring

lemma shiftZ_id {z : ℂ} (h1 : -1 ≤ z.re) (h2 : z.re < 1) : shiftZ z = z := by
  unfold shiftZ shiftInt
  have hfl : Int.floor ((z.re + 1) / 2) = 0 := by
    rw [Int.floor_eq_zero_iff]; constructor <;> linarith
  rw [hfl]; simp

def PhiFuel (l : ℕ) (x : ℝ) : ℕ → ℂ → ℂ
  | 0, z =>
    let w := shiftZ z
    if (hMod w).re ≤ 0 then A_ker l w x else B_ker l w x
  | n + 1, z =>
    let w := shiftZ z
    if 1 ≤ ‖w‖ then
      if (hMod w).re ≤ 0 then A_ker l w x else B_ker l w x
    else
      -(HalfLog.Modular.factor w)⁻¹ * PhiFuel l x n (-1 / w) +
        2 * (waveDeriv l w x + (HalfLog.Modular.factor w)⁻¹ * waveDeriv l (-1 / w) x)

lemma PhiFuel_eq_of_ge (l : ℕ) (x : ℝ) :
    ∀ m₁ m₂ : ℕ, ∀ z : ℂ, 0 < z.im → latticeCount z ≤ m₁ → latticeCount z ≤ m₂ →
      PhiFuel l x m₁ z = PhiFuel l x m₂ z := by
  intro m₁
  induction m₁ with
  | zero =>
    intro m₂ z hz h1 h2
    have hw_im : 0 < (shiftZ z).im := by rw [shiftZ_im]; exact hz
    have hlc_w : latticeCount (shiftZ z) = 0 := by
      unfold shiftZ; rw [latticeCount_shift hz]; omega
    have hge1 : 1 ≤ ‖shiftZ z‖ := by
      by_contra hlt
      push Not at hlt
      have hmem : (1, 0) ∈ latticeFinset (shiftZ z) := (mem_latticeFinset hw_im).mpr (by simpa using hlt)
      have hpos : 0 < latticeCount (shiftZ z) := Finset.card_pos.mpr ⟨(1, 0), hmem⟩
      omega
    cases m₂ with
    | zero => rfl
    | succ m₂ => simp [PhiFuel, hge1]
  | succ m₁ ih =>
    intro m₂ z hz h1 h2
    have hw_im : 0 < (shiftZ z).im := by rw [shiftZ_im]; exact hz
    have hlc_w : latticeCount (shiftZ z) = latticeCount z := by
      unfold shiftZ; exact latticeCount_shift hz _
    by_cases hge1 : 1 ≤ ‖shiftZ z‖
    · cases m₂ with
      | zero => simp [PhiFuel, hge1]
      | succ m₂ => simp [PhiFuel, hge1]
    · push Not at hge1
      have hpos : 0 < latticeCount (shiftZ z) :=
        Finset.card_pos.mpr ⟨(1, 0), (mem_latticeFinset hw_im).mpr (by simpa using hge1)⟩
      cases m₂ with
      | zero => omega
      | succ m₂ =>
        have hlt : latticeCount (-1 / shiftZ z) < latticeCount (shiftZ z) := latticeCount_inv_lt hw_im hge1
        have hinv_im : 0 < (-1 / shiftZ z).im := by
          rw [neg_div, one_div (shiftZ z), Complex.neg_im, Complex.inv_im, ← neg_div, neg_neg]
          exact div_pos hw_im (Complex.normSq_pos.mpr (HalfLog.Modular.nz hw_im))
        simp only [PhiFuel, not_le.mpr hge1, ↓reduceIte]
        rw [ih m₂ (-1 / shiftZ z) hinv_im (by omega) (by omega)]

def Phi (l : ℕ) (z : ℂ) (x : ℝ) : ℂ := PhiFuel l x (latticeCount z) z

lemma Phi_period (l : ℕ) {z : ℂ} (hz : 0 < z.im) (x : ℝ) :
    Phi l (2 + z) x = Phi l z x := by
  have h2z : 2 + z = z + ((2 * (1 : ℤ) : ℤ) : ℂ) := by push_cast; ring
  have hlc : latticeCount (2 + z) = latticeCount z := by rw [h2z]; exact latticeCount_shift hz 1
  unfold Phi
  rw [hlc]
  cases hc : latticeCount z with
  | zero => simp [PhiFuel, shiftZ_period]
  | succ n => simp [PhiFuel, shiftZ_period]

lemma Phi_of_inFund (l : ℕ) {z : ℂ} (hz : 0 < z.im) (hn : 1 ≤ ‖shiftZ z‖) (x : ℝ) :
    Phi l z x = if (hMod (shiftZ z)).re ≤ 0 then A_ker l (shiftZ z) x else B_ker l (shiftZ z) x := by
  unfold Phi
  cases latticeCount z with
  | zero => simp [PhiFuel]
  | succ n => simp [PhiFuel, hn]

lemma Phi_of_lt_one (l : ℕ) {z : ℂ} (hz : 0 < z.im) (hn : ‖shiftZ z‖ < 1) (x : ℝ) :
    Phi l z x = -(HalfLog.Modular.factor (shiftZ z))⁻¹ * Phi l (-1 / shiftZ z) x +
      2 * (waveDeriv l (shiftZ z) x + (HalfLog.Modular.factor (shiftZ z))⁻¹ * waveDeriv l (-1 / shiftZ z) x) := by
  have hw_im : 0 < (shiftZ z).im := by rw [shiftZ_im]; exact hz
  have hlc_w : latticeCount (shiftZ z) = latticeCount z := by unfold shiftZ; exact latticeCount_shift hz _
  have hpos : 0 < latticeCount z := by
    rw [← hlc_w]; exact Finset.card_pos.mpr ⟨(1, 0), (mem_latticeFinset hw_im).mpr (by simpa using hn)⟩
  have hlt : latticeCount (-1 / shiftZ z) < latticeCount z := by
    rw [← hlc_w]; exact latticeCount_inv_lt hw_im hn
  have hinv_im : 0 < (-1 / shiftZ z).im := by
    rw [neg_div, one_div (shiftZ z), Complex.neg_im, Complex.inv_im, ← neg_div, neg_neg]
    exact div_pos hw_im (Complex.normSq_pos.mpr (HalfLog.Modular.nz hw_im))
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  unfold Phi
  conv_lhs => rw [hm]
  simp only [PhiFuel, not_le.mpr hn, ↓reduceIte]
  rw [PhiFuel_eq_of_ge l x m (latticeCount (-1 / shiftZ z)) (-1 / shiftZ z) hinv_im (by omega) le_rfl]

lemma factor_diff {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ HalfLog.Modular.factor z := by
  unfold HalfLog.Modular.factor Complex.sqrt
  have hslit : -Complex.I * z ∈ Complex.slitPlane := by
    left
    have hr : (-Complex.I * z).re = z.im := by simp
    rwa [hr]
  exact ((differentiableAt_id.const_mul (-Complex.I)).cpow_const hslit)

lemma Phi_shift_int (l : ℕ) {z : ℂ} (hz : 0 < z.im) (k : ℤ) (x : ℝ) :
    Phi l (z + ((2 * k : ℤ) : ℂ)) x = Phi l z x := by
  have hlc : latticeCount (z + ((2 * k : ℤ) : ℂ)) = latticeCount z := latticeCount_shift hz k
  have hsh : shiftZ (z + ((2 * k : ℤ) : ℂ)) = shiftZ z := by
    unfold shiftZ shiftInt
    have hre : ((z + ((2 * k : ℤ) : ℂ)).re + 1) / 2 = (z.re + 1) / 2 + (k : ℝ) := by
      simp; ring
    rw [hre, Int.floor_add_intCast]
    push_cast; ring
  unfold Phi
  rw [hlc]
  cases latticeCount z with
  | zero => dsimp only [PhiFuel]; rw [hsh]
  | succ n => dsimp only [PhiFuel]; rw [hsh]

set_option maxHeartbeats 800000 in
lemma Phi_diff (l : ℕ) (x : ℝ) :
    ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ (fun ζ : ℂ => Phi l ζ x) z := by
  intro z hz
  induction hN : latticeCount z using Nat.strong_induction_on generalizing z with
  | ind N ih =>
    let k : ℤ := shiftInt z
    set w : ℂ := shiftZ z with hw_def
    have hw_im : 0 < w.im := by rw [hw_def, shiftZ_im]; exact hz
    obtain ⟨hw_re1, hw_re2⟩ := shiftZ_re z
    have hshift_eq : ∀ ζ : ℂ, 0 < ζ.im → Phi l ζ x = Phi l (ζ + ((2 * k : ℤ) : ℂ)) x :=
      fun ζ hζ => (Phi_shift_int l hζ k x).symm
    have hreduce : DifferentiableAt ℂ (fun ζ : ℂ => Phi l ζ x) w →
        DifferentiableAt ℂ (fun ζ : ℂ => Phi l ζ x) z := by
      intro hdw
      have hcomp : DifferentiableAt ℂ (fun ζ : ℂ => Phi l (ζ + ((2 * k : ℤ) : ℂ)) x) z :=
        hdw.comp z (differentiableAt_id.add_const _)
      have hev : (fun ζ : ℂ => Phi l ζ x) =ᶠ[𝓝 z] fun ζ : ℂ => Phi l (ζ + ((2 * k : ℤ) : ℂ)) x := by
        filter_upwards [(isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_im).mem_nhds hz] with ζ hζ
        exact hshift_eq ζ hζ
      exact hcomp.congr_of_eventuallyEq hev
    apply hreduce
    have hlc_w : latticeCount w = N := by
      rw [hw_def]; unfold shiftZ; rw [latticeCount_shift hz, hN]
    by_cases hwm1 : w.re = -1
    · have hnorm_gt : 1 < ‖w‖ := by
        have hsq : 1 < ‖w‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply, hwm1]; nlinarith
        nlinarith [norm_nonneg w]
      have hw_eq_v : w + 2 = 1 + Complex.I * (w.im : ℂ) := by apply Complex.ext <;> simp [hwm1]; ring
      have hh_neg : (hMod w).re < 0 := by
        have hper := hMod_period hw_im
        rw [show (2 : ℂ) + w = w + 2 by ring, hw_eq_v] at hper
        rw [← hper]; exact (hMod_vert_neg_real hw_im).2
      have hw_inf : inFund w := ⟨by rw [hwm1]; norm_num, hnorm_gt.le, hw_im⟩
      have hth_ne : jacobiTheta w ≠ 0 := theta_ne_zero_of_inFund hw_inf
      have hh_ne : hMod w ≠ 0 := hMod_ne_zero_of_inFund hw_inf
      have hav : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, hMod (arc t) ≠ hMod w := fun t ht h0 => by
        have hpos := (hMod_arc_pos_real ht).2
        rw [h0] at hpos; linarith
      have hA_d : DifferentiableAt ℂ (fun ζ : ℂ => A_ker l ζ x) w :=
        A_ker_diff l hw_im hth_ne hh_ne hav x
      have hfeq : (fun ζ : ℂ => Phi l ζ x) =ᶠ[𝓝 w] fun ζ : ℂ => A_ker l ζ x := by
        have hnhds1 : {ζ : ℂ | 0 < ζ.im} ∈ 𝓝 w :=
          (isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_im).mem_nhds hw_im
        have hnhds2 : {ζ : ℂ | -2 < ζ.re ∧ ζ.re < 0} ∈ 𝓝 w :=
          Filter.inter_mem
            ((isOpen_lt (continuous_const (y := (-2 : ℝ))) Complex.continuous_re).mem_nhds (show (-2 : ℝ) < w.re by linarith))
            ((isOpen_lt Complex.continuous_re (continuous_const (y := (0 : ℝ)))).mem_nhds (show w.re < 0 by linarith))
        have hnhds3 : {ζ : ℂ | 1 < ‖ζ‖} ∈ 𝓝 w :=
          (isOpen_lt (continuous_const (y := (1 : ℝ))) continuous_norm).mem_nhds hnorm_gt
        have hnhds4 : {ζ : ℂ | 1 < ‖ζ + 2‖} ∈ 𝓝 w := by
          have hnorm2 : 1 < ‖w + 2‖ := by
            have hsq : 1 < ‖w + 2‖ ^ 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply]
              have hre2 : (w + 2).re = 1 := by simp [hwm1]; norm_num
              have him2 : (w + 2).im = w.im := by simp
              rw [hre2, him2]
              have : 0 < w.im * w.im := mul_pos hw_im hw_im
              linarith
            nlinarith [norm_nonneg (w + 2)]
          exact ((continuousAt_id.add continuousAt_const).norm).eventually (lt_mem_nhds hnorm2)
        have hnhds5 : {ζ : ℂ | (hMod ζ).re < 0} ∈ 𝓝 w :=
          (Complex.continuous_re.continuousAt.comp (f := hMod) (hMod_diff hw_im).continuousAt).eventually (gt_mem_nhds hh_neg)
        filter_upwards [hnhds1, hnhds2, hnhds3, hnhds4, hnhds5] with ζ h1 ⟨h2l, h2r⟩ h3 h4 h5
        by_cases hge : -1 ≤ ζ.re
        · have hsh : shiftZ ζ = ζ := shiftZ_id hge (by linarith)
          rw [Phi_of_inFund l h1 (by rw [hsh]; exact h3.le), hsh, if_pos h5.le]
        · push Not at hge
          have hsh : shiftZ ζ = ζ + 2 := by
            have h1' : -1 ≤ (ζ + 2).re := by simp; linarith
            have h2' : (ζ + 2).re < 1 := by simp; linarith
            have hper := shiftZ_period ζ
            rw [show (2 : ℂ) + ζ = ζ + 2 by ring] at hper
            rw [← hper, shiftZ_id h1' h2']
          have h5' : (hMod (ζ + 2)).re < 0 := by
            have hper := hMod_period h1
            rw [show (2 : ℂ) + ζ = ζ + 2 by ring] at hper
            rwa [hper]
          rw [Phi_of_inFund l h1 (by rw [hsh]; exact h4.le), hsh, if_pos h5'.le]
          rw [show ζ + 2 = 2 + ζ by ring, A_ker_period l h1 x]
      exact hA_d.congr_of_eventuallyEq hfeq
    · have hw_re_abs : |w.re| < 1 := abs_lt.mpr ⟨lt_of_le_of_ne hw_re1 (Ne.symm hwm1), hw_re2⟩
      rcases lt_trichotomy ‖w‖ 1 with hlt | heq1 | hgt
      · have hinv_im : 0 < (-1 / w).im := by
          rw [neg_div, one_div w, Complex.neg_im, Complex.inv_im, ← neg_div, neg_neg]
          exact div_pos hw_im (Complex.normSq_pos.mpr (HalfLog.Modular.nz hw_im))
        have hlc_lt : latticeCount (-1 / w) < N := by rw [← hlc_w]; exact latticeCount_inv_lt hw_im hlt
        have hd_inv : DifferentiableAt ℂ (fun ζ : ℂ => Phi l ζ x) (-1 / w) :=
          ih (latticeCount (-1 / w)) hlc_lt (-1 / w) hinv_im rfl
        have hinv_d : DifferentiableAt ℂ (fun ζ : ℂ => (-1 : ℂ) / ζ) w :=
          (differentiableAt_const (-1 : ℂ)).div differentiableAt_id (HalfLog.Modular.nz hw_im)
        have hfac_d : DifferentiableAt ℂ (fun ζ : ℂ => (HalfLog.Modular.factor ζ)⁻¹) w :=
          (factor_diff hw_im).inv (HalfLog.Modular.factor_ne hw_im)
        have hrhs_d : DifferentiableAt ℂ (fun ζ : ℂ =>
            -(HalfLog.Modular.factor ζ)⁻¹ * Phi l (-1 / ζ) x +
              2 * (waveDeriv l ζ x + (HalfLog.Modular.factor ζ)⁻¹ * waveDeriv l (-1 / ζ) x)) w :=
          (hfac_d.neg.mul (hd_inv.comp w hinv_d)).add
            (((waveDeriv_diff_z l hw_im x).add (hfac_d.mul ((waveDeriv_diff_z l hinv_im x).comp w hinv_d))).const_mul 2)
        have hfeq : (fun ζ : ℂ => Phi l ζ x) =ᶠ[𝓝 w] fun ζ : ℂ =>
            -(HalfLog.Modular.factor ζ)⁻¹ * Phi l (-1 / ζ) x +
              2 * (waveDeriv l ζ x + (HalfLog.Modular.factor ζ)⁻¹ * waveDeriv l (-1 / ζ) x) := by
          have h1 : {ζ : ℂ | 0 < ζ.im} ∈ 𝓝 w :=
            (isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_im).mem_nhds hw_im
          have h2 : {ζ : ℂ | |ζ.re| < 1} ∈ 𝓝 w :=
            (isOpen_lt Complex.continuous_re.abs (continuous_const (y := (1 : ℝ)))).mem_nhds hw_re_abs
          have h3 : {ζ : ℂ | ‖ζ‖ < 1} ∈ 𝓝 w :=
            (isOpen_lt continuous_norm (continuous_const (y := (1 : ℝ)))).mem_nhds hlt
          filter_upwards [h1, h2, h3] with ζ hζ1 hζ2 hζ3
          have hsh : shiftZ ζ = ζ := shiftZ_id (abs_lt.mp hζ2).1.le (abs_lt.mp hζ2).2
          rw [Phi_of_lt_one l hζ1 (by rwa [hsh]), hsh]
        exact hrhs_d.congr_of_eventuallyEq hfeq
      · obtain ⟨t, ht1, ht2, htre, htim⟩ := arc_re_surj (abs_lt.mp hw_re_abs).1 (abs_lt.mp hw_re_abs).2
        have hsq : w.re ^ 2 + w.im ^ 2 = 1 := by
          have h1 : ‖w‖ ^ 2 = 1 := by rw [heq1]; norm_num
          rw [Complex.sq_norm, Complex.normSq_apply] at h1; nlinarith
        have him_eq : w.im = Real.sqrt (1 - w.re ^ 2) := by
          rw [show 1 - w.re ^ 2 = w.im ^ 2 by linarith, Real.sqrt_sq hw_im.le]
        have hw_arc : w = arc t := by apply Complex.ext <;> simp [htre, htim, him_eq]
        have hh_pos : 0 < (hMod w).re := by rw [hw_arc]; exact (hMod_arc_pos_real ⟨ht1, ht2⟩).2
        have hw_inf : inFund w := ⟨hw_re_abs.le, heq1.ge, hw_im⟩
        have hth_ne : jacobiTheta w ≠ 0 := theta_ne_zero_of_inFund hw_inf
        have hh_ne : hMod w ≠ 0 := hMod_ne_zero_of_inFund hw_inf
        have hav : ∀ s : ℝ, 0 < s → hMod (1 + Complex.I * (s : ℂ)) ≠ hMod w := fun s hs h0 => by
          have hneg := (hMod_vert_neg_real hs).2
          rw [h0] at hneg; linarith
        have hB_d : DifferentiableAt ℂ (fun ζ : ℂ => B_ker l ζ x) w :=
          B_ker_diff l hw_im hth_ne hh_ne hav x
        have hinv_re : |(-1 / w).re| < 1 := by
          rw [hw_arc, ← arc_neg t]
          have hmt : -t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
          rw [arc_re, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + (-t) ^ 2), div_lt_one (by positivity)]
          rw [abs_mul, abs_of_pos two_pos]
          have hsq' : 0 < (1 - |-t|) ^ 2 := sq_pos_of_pos (by linarith [abs_lt.mpr hmt])
          nlinarith [sq_abs (-t)]
        have hinv_cont : ContinuousAt (fun ζ : ℂ => (-1 : ℂ) / ζ) w :=
          continuousAt_const.div continuousAt_id (HalfLog.Modular.nz hw_im)
        have hfeq : (fun ζ : ℂ => Phi l ζ x) =ᶠ[𝓝 w] fun ζ : ℂ => B_ker l ζ x := by
          have h1 : {ζ : ℂ | 0 < ζ.im} ∈ 𝓝 w :=
            (isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_im).mem_nhds hw_im
          have h2 : {ζ : ℂ | |ζ.re| < 1} ∈ 𝓝 w :=
            (isOpen_lt Complex.continuous_re.abs (continuous_const (y := (1 : ℝ)))).mem_nhds hw_re_abs
          have h3 : {ζ : ℂ | 0 < (hMod ζ).re} ∈ 𝓝 w :=
            (Complex.continuous_re.continuousAt.comp (f := hMod) (hMod_diff hw_im).continuousAt).eventually (lt_mem_nhds hh_pos)
          have h4 : {ζ : ℂ | |(-1 / ζ).re| < 1} ∈ 𝓝 w :=
            hinv_cont.preimage_mem_nhds ((isOpen_lt Complex.continuous_re.abs (continuous_const (y := (1 : ℝ)))).mem_nhds hinv_re)
          filter_upwards [h1, h2, h3, h4] with ζ hζ1 hζ2 hζ3 hζ4
          have hsh : shiftZ ζ = ζ := shiftZ_id (abs_lt.mp hζ2).1.le (abs_lt.mp hζ2).2
          by_cases hge1 : 1 ≤ ‖ζ‖
          · rw [Phi_of_inFund l hζ1 (by rwa [hsh]), hsh, if_neg (not_le.mpr hζ3)]
          · push Not at hge1
            have hinv_im : 0 < (-1 / ζ).im := by
              rw [neg_div, one_div ζ, Complex.neg_im, Complex.inv_im, ← neg_div, neg_neg]
              exact div_pos hζ1 (Complex.normSq_pos.mpr (HalfLog.Modular.nz hζ1))
            have hinv_norm : 1 ≤ ‖-1 / ζ‖ := by
              rw [norm_div, norm_neg, norm_one, one_div]
              exact (one_le_inv₀ (norm_pos_iff.mpr (HalfLog.Modular.nz hζ1))).mpr hge1.le
            have hsh_inv : shiftZ (-1 / ζ) = -1 / ζ := shiftZ_id (abs_lt.mp hζ4).1.le (abs_lt.mp hζ4).2
            have hinv_hpos : 0 < (hMod (-1 / ζ)).re := by rwa [hMod_S hζ1]
            have hPhi_inv : Phi l (-1 / ζ) x = B_ker l (-1 / ζ) x := by
              rw [Phi_of_inFund l hinv_im (by rwa [hsh_inv]), hsh_inv, if_neg (not_le.mpr hinv_hpos)]
            rw [Phi_of_lt_one l hζ1 (by rwa [hsh]), hsh, hPhi_inv]
            unfold B_ker
            rw [J_ker_S l hζ1 x]
            have hfac_ne : HalfLog.Modular.factor ζ ≠ 0 := HalfLog.Modular.factor_ne hζ1
            field_simp [hfac_ne]; ring
        exact hB_d.congr_of_eventuallyEq hfeq
      · have hw_F : fundOpen w := ⟨hw_re_abs, hgt, hw_im⟩
        have hw_inf : inFund w := ⟨hw_re_abs.le, hgt.le, hw_im⟩
        have hth_ne := theta_ne_zero_of_inFund hw_inf
        have hh_ne := hMod_ne_zero_of_inFund hw_inf
        obtain ⟨hav_a, _⟩ := hMod_fundOpen_avoid_bdry hw_F
        have hA_d : DifferentiableAt ℂ (fun ζ : ℂ => A_ker l ζ x) w :=
          A_ker_diff l hw_im hth_ne hh_ne hav_a x
        have hfeq : (fun ζ : ℂ => Phi l ζ x) =ᶠ[𝓝 w] fun ζ : ℂ => A_ker l ζ x := by
          have h1 : {ζ : ℂ | 0 < ζ.im} ∈ 𝓝 w :=
            (isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_im).mem_nhds hw_im
          have h2 : {ζ : ℂ | |ζ.re| < 1} ∈ 𝓝 w :=
            (isOpen_lt Complex.continuous_re.abs (continuous_const (y := (1 : ℝ)))).mem_nhds hw_re_abs
          have h3 : {ζ : ℂ | 1 < ‖ζ‖} ∈ 𝓝 w :=
            (isOpen_lt (continuous_const (y := (1 : ℝ))) continuous_norm).mem_nhds hgt
          filter_upwards [h1, h2, h3] with ζ hζ1 hζ2 hζ3
          have hsh : shiftZ ζ = ζ := shiftZ_id (abs_lt.mp hζ2).1.le (abs_lt.mp hζ2).2
          rw [Phi_of_inFund l hζ1 (by rw [hsh]; exact hζ3.le), hsh]
          split_ifs
          · rfl
          · exact (A_ker_eq_B_ker l ⟨hζ2, hζ3, hζ1⟩ x).symm
        exact hA_d.congr_of_eventuallyEq hfeq

lemma Phi_eq_A_ker_high (l : ℕ) {z : ℂ} (hz : 1 < z.im) (x : ℝ) :
    Phi l z x = A_ker l z x := by
  have hz_pos : 0 < z.im := by linarith
  have hw_im : 1 < (shiftZ z).im := by rwa [shiftZ_im]
  have hw_norm : 1 < ‖shiftZ z‖ := lt_of_lt_of_le hw_im (Complex.im_le_norm _)
  obtain ⟨h1, h2⟩ := shiftZ_re z
  have hA_sh : A_ker l (shiftZ z) x = A_ker l z x := by
    have hper : ∀ k : ℤ, ∀ ζ : ℂ, 0 < ζ.im → A_ker l (ζ + ((2 * k : ℤ) : ℂ)) x = A_ker l ζ x := by
      intro k
      induction k using Int.induction_on with
      | zero => intro ζ _; simp
      | succ n ih =>
        intro ζ hζ
        have heq : ζ + ((2 * ((n : ℤ) + 1) : ℤ) : ℂ) = 2 + (ζ + ((2 * (n : ℤ) : ℤ) : ℂ)) := by push_cast; ring
        rw [heq, A_ker_period l (by simp [hζ]) x, ih ζ hζ]
      | pred n ih =>
        intro ζ hζ
        have hζ' : 0 < (ζ + ((2 * (-(n : ℤ) - 1) : ℤ) : ℂ)).im := by simp [hζ]
        have heq : 2 + (ζ + ((2 * (-(n : ℤ) - 1) : ℤ) : ℂ)) = ζ + ((2 * (-(n : ℤ)) : ℤ) : ℂ) := by push_cast; ring
        rw [← A_ker_period l hζ' x, heq, ih ζ hζ]
    unfold shiftZ; exact hper (shiftInt z) z hz_pos
  rw [Phi_of_inFund l hz_pos hw_norm.le, ← hA_sh]
  set w : ℂ := shiftZ z with hw_def
  split_ifs with hre
  · rfl
  · by_cases hre_m1 : w.re = -1
    · exfalso
      have hw_pos : 0 < w.im := by linarith
      have heq : 2 + w = 1 + Complex.I * (w.im : ℂ) := by apply Complex.ext <;> simp [hre_m1]; norm_num
      have hneg := (hMod_vert_neg_real hw_pos).2
      rw [← heq, hMod_period hw_pos] at hneg
      exact hre hneg.le
    · have habs : |w.re| < 1 := abs_lt.mpr ⟨lt_of_le_of_ne h1 (Ne.symm hre_m1), h2⟩
      exact (A_ker_eq_B_ker l ⟨habs, hw_norm, by linarith⟩ x).symm

lemma sl2_im_formula {a b c d : ℤ} (hdet : a * d - b * c = 1) {z₀ : ℂ} (hz₀ : 0 < z₀.im) :
    (((a : ℂ) * z₀ + (b : ℂ)) / ((c : ℂ) * z₀ + (d : ℂ))).im =
      z₀.im / ‖(c : ℂ) * z₀ + (d : ℂ)‖ ^ 2 := by
  have hden_ne : (c : ℂ) * z₀ + (d : ℂ) ≠ 0 := by
    intro h0
    have hi := congrArg Complex.im h0
    have hr := congrArg Complex.re h0
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
      Complex.zero_im, Complex.add_re, Complex.mul_re, sub_zero, Complex.zero_re] at hi hr
    have hi' : (c : ℝ) * z₀.im = 0 := by linarith
    have hc0 : (c : ℝ) = 0 := (mul_eq_zero.mp hi').resolve_right hz₀.ne'
    have hc0' : c = 0 := by exact_mod_cast hc0
    have hd0r : (d : ℝ) = 0 := by rw [hc0] at hr; linarith
    have hd0 : d = 0 := by exact_mod_cast hd0r
    rw [hc0', hd0] at hdet; omega
  rw [Complex.div_im, Complex.sq_norm, ← sub_div]
  have h1 : (((a : ℂ) * z₀ + (b : ℂ)).im * ((c : ℂ) * z₀ + (d : ℂ)).re -
      ((a : ℂ) * z₀ + (b : ℂ)).re * ((c : ℂ) * z₀ + (d : ℂ)).im) = ((a * d - b * c : ℤ) : ℝ) * z₀.im := by
    simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, zero_mul, sub_zero, Int.cast_sub, Int.cast_mul]
    ring
  rw [h1, hdet, Int.cast_one, one_mul]

lemma sl2_im_bounds {a b c d : ℤ} (hdet : a * d - b * c = 1) {z₀ z : ℂ} (hz₀ : 0 < z₀.im) (hz₀1 : z₀.im ≤ 1)
    (hzeq : z = ((a : ℂ) * z₀ + (b : ℂ)) / ((c : ℂ) * z₀ + (d : ℂ)))
    (hden1 : ‖(c : ℂ) * z₀ + (d : ℂ)‖ ≤ 1) :
    z₀.im ≤ z.im ∧ z.im ≤ z₀.im⁻¹ := by
  have hden_ne : (c : ℂ) * z₀ + (d : ℂ) ≠ 0 := by
    intro h0
    have hi := congrArg Complex.im h0
    have hr := congrArg Complex.re h0
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
      Complex.zero_im, Complex.add_re, Complex.mul_re, sub_zero, Complex.zero_re] at hi hr
    have hi' : (c : ℝ) * z₀.im = 0 := by linarith
    have hc0 : (c : ℝ) = 0 := (mul_eq_zero.mp hi').resolve_right hz₀.ne'
    have hc0' : c = 0 := by exact_mod_cast hc0
    have hd0r : (d : ℝ) = 0 := by rw [hc0] at hr; linarith
    have hd0 : d = 0 := by exact_mod_cast hd0r
    rw [hc0', hd0] at hdet; omega
  have hden_pos : 0 < ‖(c : ℂ) * z₀ + (d : ℂ)‖ := norm_pos_iff.mpr hden_ne
  have hz_im_eq : z.im = z₀.im / ‖(c : ℂ) * z₀ + (d : ℂ)‖ ^ 2 := by rw [hzeq]; exact sl2_im_formula hdet hz₀
  constructor
  · rw [hz_im_eq, le_div_iff₀ (pow_pos hden_pos 2)]
    have hsq : ‖(c : ℂ) * z₀ + (d : ℂ)‖ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  · by_cases hc0 : c = 0
    · have hd1 : |d| = 1 := by
        rw [hc0, mul_zero, sub_zero] at hdet
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨_, hd⟩ | ⟨_, hd⟩ <;> simp [hd]
      have hn1 : ‖(c : ℂ) * z₀ + (d : ℂ)‖ = 1 := by
        rw [hc0, Int.cast_zero, zero_mul, zero_add]
        have h1 : ‖(d : ℂ)‖ = |(d : ℝ)| := by rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
        rw [h1]; exact_mod_cast hd1
      rw [hz_im_eq, hn1, one_pow, div_one]
      exact hz₀1.trans ((one_le_inv₀ hz₀).mpr hz₀1)
    · have hdn : z₀.im ≤ ‖(c : ℂ) * z₀ + (d : ℂ)‖ := by
        have h1 := Complex.abs_im_le_norm ((c : ℂ) * z₀ + (d : ℂ))
        have h2 : ((c : ℂ) * z₀ + (d : ℂ)).im = (c : ℝ) * z₀.im := by simp
        rw [h2, abs_mul, abs_of_pos hz₀] at h1
        have hc1 : (1 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast Int.one_le_abs hc0
        nlinarith
      rw [hz_im_eq, div_le_iff₀ (pow_pos hden_pos 2)]
      have hsq : z₀.im ^ 2 ≤ ‖(c : ℂ) * z₀ + (d : ℂ)‖ ^ 2 := pow_le_pow_left₀ hz₀.le hdn 2
      calc z₀.im = z₀.im⁻¹ * z₀.im ^ 2 := by field_simp [hz₀.ne']
        _ ≤ z₀.im⁻¹ * ‖(c : ℂ) * z₀ + (d : ℂ)‖ ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)

end Ux01Proof
