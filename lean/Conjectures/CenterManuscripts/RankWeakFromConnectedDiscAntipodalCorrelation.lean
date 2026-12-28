import Mathlib
theorem discAntipodalCorrelationBound {L g : ℂ → ℂ} {n : ℕ} (hgana : AnalyticAt ℂ g 1)
    (hg1 : g 1 ≠ 0) (hLg : L =ᶠ[nhds 1] fun z : ℂ => (z - 1) ^ n • g z) :
    ∃ c0 C : ℝ, 0 < c0 ∧ 0 < C ∧ ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      c0 * ε ^ (2 * n + 2) ≤
        ‖∫ w in Metric.ball (1 : ℂ) ε, L w * starRingEnd ℂ (L (2 - w))‖ ∧
      ‖∫ w in Metric.ball (1 : ℂ) ε, L w * starRingEnd ℂ (L (2 - w))‖ ≤
        C * ε ^ (2 * n + 2) := by
  have hg1norm : 0 < ‖g 1‖ := norm_pos_iff.mpr hg1
  refine ⟨(3 * Real.pi / 4) * (‖g 1‖ ^ 2 / 2) / 2 ^ (2 * n),
    Real.pi * (‖g 1‖ + 1) ^ 2,
    div_pos (mul_pos (by positivity) (div_pos (pow_pos hg1norm 2) (by norm_num))) (by positivity),
    by positivity, ?_⟩
  have hg_event : ∀ᶠ w : ℂ in nhds (1 : ℂ), AnalyticAt ℂ g w :=
    hgana.eventually_analyticAt
  have hclose_event : ∀ᶠ w : ℂ in nhds (1 : ℂ), ‖g w - g 1‖ < ‖g 1‖ / 8 := by
    have hmem := hgana.continuousAt (Metric.ball_mem_nhds (g 1)
      (by positivity : (0 : ℝ) < ‖g 1‖ / 8))
    filter_upwards [hmem] with w hw
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hnorm_event : ∀ᶠ w : ℂ in nhds (1 : ℂ), ‖g w‖ < ‖g 1‖ + 1 := by
    have hcont : ContinuousAt (fun w : ℂ => ‖g w‖) 1 := hgana.continuousAt.norm
    have hmem := hcont (Metric.ball_mem_nhds ‖g 1‖ (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hmem] with w hw
    have hw' : |‖g w‖ - ‖g 1‖| < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] using hw
    have hle : ‖g w‖ - ‖g 1‖ ≤ |‖g w‖ - ‖g 1‖| := le_abs_self _
    linarith
  have hLeq_event : ∀ᶠ w : ℂ in nhds (1 : ℂ),
      L =ᶠ[nhds w] fun z : ℂ => (z - 1) ^ n • g z :=
    Filter.EventuallyEq.eventuallyEq_nhds hLg
  obtain ⟨δ1, hδ1pos, hδ1⟩ := Metric.eventually_nhds_iff.mp
    ((hg_event.and hclose_event).and (hnorm_event.and hLeq_event))
  set δ : ℝ := min δ1 1 with hδdef
  have hδpos : 0 < δ := lt_min hδ1pos one_pos
  refine Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδpos, fun ε hεmem => ?_⟩
  obtain ⟨hεδ, hεpos⟩ := hεmem
  have hε0 : 0 < ε := hεpos
  have hεδ' : ε < δ := by
    have hεδist : dist ε 0 < δ := hεδ
    rw [dist_zero_right, Real.norm_of_nonneg (le_of_lt hε0)] at hεδist
    exact hεδist
  have hεδ1 : ε < δ1 := lt_of_lt_of_le hεδ' (min_le_left δ1 1)
  have hprop : ∀ w : ℂ, dist w 1 < δ1 →
      AnalyticAt ℂ g w ∧ ‖g w - g 1‖ < ‖g 1‖ / 8 ∧ ‖g w‖ < ‖g 1‖ + 1 ∧
        L w = (w - 1) ^ n * g w := by
    intro w hw
    obtain ⟨⟨hana, hclose⟩, hnorm, hLeq⟩ := hδ1 (y := w) hw
    refine ⟨hana, hclose, hnorm, ?_⟩
    have heq := hLeq.eq_of_nhds
    simpa [smul_eq_mul] using heq
  have hdist2 : ∀ w : ℂ, dist (2 - w) 1 = dist w 1 := by
    intro w
    rw [dist_eq_norm, dist_eq_norm]
    have h1 : (2 - w) - 1 = -(w - 1) := by ring
    rw [h1, norm_neg]
  have hFw : ∀ w : ℂ, dist w 1 < δ1 →
      L w * starRingEnd ℂ (L (2 - w)) =
        (w - 1) ^ n * g w * starRingEnd ℂ ((1 - w) ^ n * g (2 - w)) := by
    intro w hw
    have hw2 : dist (2 - w) 1 < δ1 := by rw [hdist2 w]; exact hw
    have hL2 := (hprop (2 - w) hw2).2.2.2
    have h2w : (2 - w) - 1 = 1 - w := by ring
    rw [h2w] at hL2
    rw [(hprop w hw).2.2.2, hL2]
  have hRe_g : ∀ w : ℂ, dist w 1 < δ1 →
      ‖g 1‖ ^ 2 / 2 ≤ (g w * starRingEnd ℂ (g (2 - w))).re := by
    intro w hw
    have hw2 : dist (2 - w) 1 < δ1 := by rw [hdist2 w]; exact hw
    have ha := (hprop w hw).2.1
    have hb := (hprop (2 - w) hw2).2.1
    have hb_norm : ‖g (2 - w)‖ ≤ ‖g 1‖ + ‖g 1‖ / 8 := by
      have htri : ‖g (2 - w)‖ ≤ ‖g (2 - w) - g 1‖ + ‖g 1‖ := by
        have h := dist_triangle (g (2 - w)) (g 1) 0
        simpa [dist_eq_norm] using h
      linarith [hb.le]
    have hdiff : ‖g w * starRingEnd ℂ (g (2 - w)) -
        g 1 * starRingEnd ℂ (g 1)‖ ≤ 17 / 64 * ‖g 1‖ ^ 2 := by
      have hdecomp : g w * starRingEnd ℂ (g (2 - w)) -
          g 1 * starRingEnd ℂ (g 1) =
          (g w - g 1) * starRingEnd ℂ (g (2 - w)) +
            g 1 * starRingEnd ℂ (g (2 - w) - g 1) := by
        rw [map_sub]
        ring
      rw [hdecomp]
      have htri : ‖(g w - g 1) * starRingEnd ℂ (g (2 - w)) +
            g 1 * starRingEnd ℂ (g (2 - w) - g 1)‖ ≤
          ‖(g w - g 1) * starRingEnd ℂ (g (2 - w))‖ +
            ‖g 1 * starRingEnd ℂ (g (2 - w) - g 1)‖ := by
        have h := dist_triangle ((g w - g 1) * starRingEnd ℂ (g (2 - w))) 0
          (-(g 1 * starRingEnd ℂ (g (2 - w) - g 1)))
        simpa [dist_eq_norm] using h
      refine le_trans htri ?_
      have hterm1 : ‖(g w - g 1) * starRingEnd ℂ (g (2 - w))‖ ≤
          (‖g 1‖ / 8) * (‖g 1‖ + ‖g 1‖ / 8) := by
        rw [norm_mul]
        have hconj : ‖starRingEnd ℂ (g (2 - w))‖ = ‖g (2 - w)‖ := by
          simp only [starRingEnd_apply, norm_star]
        rw [hconj]
        exact mul_le_mul ha.le hb_norm (norm_nonneg _)
          (by positivity : (0 : ℝ) ≤ ‖g 1‖ / 8)
      have hterm2 : ‖g 1 * starRingEnd ℂ (g (2 - w) - g 1)‖ ≤
          ‖g 1‖ * (‖g 1‖ / 8) := by
        rw [norm_mul]
        have hconj : ‖starRingEnd ℂ (g (2 - w) - g 1)‖ = ‖g (2 - w) - g 1‖ := by
          simp only [starRingEnd_apply, norm_star]
        rw [hconj]
        exact mul_le_mul_of_nonneg_left hb.le (norm_nonneg _)
      have hsum : (‖g 1‖ / 8) * (‖g 1‖ + ‖g 1‖ / 8) +
          ‖g 1‖ * (‖g 1‖ / 8) = 17 / 64 * ‖g 1‖ ^ 2 := by ring
      linarith [hterm1, hterm2]
    have hbase : (g 1 * starRingEnd ℂ (g 1)).re = ‖g 1‖ ^ 2 := by
      simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hre_diff : |(g w * starRingEnd ℂ (g (2 - w)) -
        g 1 * starRingEnd ℂ (g 1)).re| ≤ 17 / 64 * ‖g 1‖ ^ 2 :=
      le_trans (Complex.abs_re_le_norm _) hdiff
    have hsplit : (g w * starRingEnd ℂ (g (2 - w))).re =
        (g 1 * starRingEnd ℂ (g 1)).re +
          (g w * starRingEnd ℂ (g (2 - w)) -
            g 1 * starRingEnd ℂ (g 1)).re := by
      rw [Complex.sub_re]
      ring
    rw [hsplit, hbase]
    have hge : -(17 / 64 * ‖g 1‖ ^ 2) ≤
        (g w * starRingEnd ℂ (g (2 - w)) -
          g 1 * starRingEnd ℂ (g 1)).re := neg_le_of_abs_le hre_diff
    nlinarith [sq_nonneg ‖g 1‖]
  have hkey : ∀ w : ℂ, dist w 1 < δ1 →
      (-1 : ℂ) ^ n * (L w * starRingEnd ℂ (L (2 - w))) =
        ((dist w 1 ^ (2 * n) : ℝ) : ℂ) *
          (g w * starRingEnd ℂ (g (2 - w))) := by
    intro w hw
    rw [hFw w hw]
    have hconj : starRingEnd ℂ ((1 - w) ^ n * g (2 - w)) =
        (-1 : ℂ) ^ n * (starRingEnd ℂ (w - 1)) ^ n *
          starRingEnd ℂ (g (2 - w)) := by
      rw [map_mul, map_pow]
      have h1w : starRingEnd ℂ (1 - w) = -starRingEnd ℂ (w - 1) := by
        have harg : (1 : ℂ) - w = -(w - 1) := by ring
        rw [harg, map_neg]
      rw [h1w, neg_pow]
    rw [hconj]
    have hzz : (w - 1) ^ n * (starRingEnd ℂ (w - 1)) ^ n =
        ((dist w 1 ^ (2 * n) : ℝ) : ℂ) := by
      rw [← map_pow]
      have hmul : (w - 1) ^ n * starRingEnd ℂ ((w - 1) ^ n) =
          ((‖(w - 1) ^ n‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hmul, norm_pow]
      congr 1
      rw [dist_eq_norm, ← pow_mul]
      congr 1
      ring
    have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← pow_add]
      have heven : Even (n + n) := ⟨n, by ring⟩
      exact heven.neg_one_pow
    calc (-1 : ℂ) ^ n * ((w - 1) ^ n * g w *
          ((-1 : ℂ) ^ n * (starRingEnd ℂ (w - 1)) ^ n *
            starRingEnd ℂ (g (2 - w))))
        = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
            ((w - 1) ^ n * (starRingEnd ℂ (w - 1)) ^ n) *
            (g w * starRingEnd ℂ (g (2 - w))) := by ring
      _ = ((dist w 1 ^ (2 * n) : ℝ) : ℂ) *
            (g w * starRingEnd ℂ (g (2 - w))) := by
          rw [hsign, hzz]
          ring
  have hFnorm : ∀ w : ℂ, dist w 1 < ε →
      ‖L w * starRingEnd ℂ (L (2 - w))‖ ≤ ε ^ (2 * n) * (‖g 1‖ + 1) ^ 2 := by
    intro w hw
    have hwδ1 : dist w 1 < δ1 := lt_trans hw hεδ1
    have hw2 : dist (2 - w) 1 < δ1 := by rw [hdist2 w]; exact hwδ1
    rw [hFw w hwδ1, norm_mul, norm_mul, norm_pow]
    have hconj : ‖starRingEnd ℂ ((1 - w) ^ n * g (2 - w))‖ =
        ‖(1 - w) ^ n‖ * ‖g (2 - w)‖ := by
      rw [map_mul, norm_mul]
      simp only [starRingEnd_apply, norm_star]
    rw [hconj, norm_pow]
    have hd1 : ‖w - 1‖ = dist w 1 := by rw [dist_eq_norm]
    have hd2 : ‖(1 : ℂ) - w‖ = dist w 1 := by
      have harg : (1 : ℂ) - w = -(w - 1) := by ring
      rw [harg, norm_neg, dist_eq_norm]
    rw [hd1, hd2]
    have hgw := (hprop w hwδ1).2.2.1.le
    have hgw2 := (hprop (2 - w) hw2).2.2.1.le
    have hdist_pow : dist w 1 ^ n * dist w 1 ^ n ≤ ε ^ (2 * n) := by
      rw [← pow_add]
      have hexp : n + n = 2 * n := by ring
      rw [hexp]
      exact pow_le_pow_left₀ (dist_nonneg) hw.le _
    have hprod : dist w 1 ^ n * ‖g w‖ * (dist w 1 ^ n * ‖g (2 - w)‖) =
        (dist w 1 ^ n * dist w 1 ^ n) * (‖g w‖ * ‖g (2 - w)‖) := by ring
    rw [hprod]
    refine mul_le_mul hdist_pow ?_ (by positivity) (by positivity)
    have hM : (0 : ℝ) ≤ ‖g 1‖ + 1 := by positivity
    calc ‖g w‖ * ‖g (2 - w)‖ ≤ (‖g 1‖ + 1) * (‖g 1‖ + 1) :=
          mul_le_mul hgw hgw2 (norm_nonneg _) hM
      _ = (‖g 1‖ + 1) ^ 2 := by ring
  have hg_cont : ContinuousOn g (Metric.ball (1 : ℂ) δ1) := by
    intro x hx
    rw [Metric.mem_ball] at hx
    exact (hprop x hx).1.continuousAt.continuousWithinAt
  have hE_cont : ContinuousOn
      (fun w : ℂ => (w - 1) ^ n * g w *
        starRingEnd ℂ ((1 - w) ^ n * g (2 - w)))
      (Metric.closedBall (1 : ℂ) ε) := by
    have hsub : Metric.closedBall (1 : ℂ) ε ⊆ Metric.ball (1 : ℂ) δ1 := by
      intro x hx
      rw [Metric.mem_closedBall] at hx
      rw [Metric.mem_ball]
      exact lt_of_le_of_lt hx hεδ1
    have hg1_cont : ContinuousOn g (Metric.closedBall (1 : ℂ) ε) :=
      hg_cont.mono hsub
    have hg2_cont : ContinuousOn (fun w : ℂ => g (2 - w))
        (Metric.closedBall (1 : ℂ) ε) := by
      refine hg_cont.comp ?_ ?_
      · exact (continuous_const.sub continuous_id).continuousOn
      · intro x hx
        rw [Metric.mem_closedBall] at hx
        rw [Metric.mem_ball, hdist2 x]
        exact lt_of_le_of_lt hx hεδ1
    have hconj_cont : ContinuousOn
        (fun w : ℂ => starRingEnd ℂ ((1 - w) ^ n * g (2 - w)))
        (Metric.closedBall (1 : ℂ) ε) := by
      have hinner : ContinuousOn (fun w : ℂ => (1 - w) ^ n * g (2 - w))
          (Metric.closedBall (1 : ℂ) ε) :=
        ((continuous_const.sub continuous_id).pow n).continuousOn.mul hg2_cont
      exact (Complex.continuous_conj.comp_continuousOn hinner).congr
        (fun w _ => rfl)
    exact (((continuous_id.sub continuous_const).pow n).continuousOn.mul
      hg1_cont).mul hconj_cont
  have hF_cont : ContinuousOn
      (fun w : ℂ => L w * starRingEnd ℂ (L (2 - w)))
      (Metric.closedBall (1 : ℂ) ε) := by
    refine hE_cont.congr (fun w hw => ?_)
    rw [Metric.mem_closedBall] at hw
    exact hFw w (lt_of_le_of_lt hw hεδ1)
  have hF_int : MeasureTheory.IntegrableOn
      (fun w : ℂ => L w * starRingEnd ℂ (L (2 - w)))
      (Metric.ball (1 : ℂ) ε) MeasureTheory.volume :=
    (hF_cont.integrableOn_compact (isCompact_closedBall (1 : ℂ) ε)).mono_set
      Metric.ball_subset_closedBall
  have hφ_cont : ContinuousOn
      (fun w : ℂ => ((-1 : ℂ) ^ n *
        (L w * starRingEnd ℂ (L (2 - w)))).re)
      (Metric.closedBall (1 : ℂ) ε) :=
    Complex.continuous_re.comp_continuousOn
      (continuousOn_const.mul hF_cont)
  have hφ_int : MeasureTheory.IntegrableOn
      (fun w : ℂ => ((-1 : ℂ) ^ n *
        (L w * starRingEnd ℂ (L (2 - w)))).re)
      (Metric.ball (1 : ℂ) ε) MeasureTheory.volume :=
    (hφ_cont.integrableOn_compact (isCompact_closedBall (1 : ℂ) ε)).mono_set
      Metric.ball_subset_closedBall
  have hvol_ball : MeasureTheory.volume (Metric.ball (1 : ℂ) ε) =
      ENNReal.ofReal (Real.pi * ε ^ 2) := by
    have hpi : (NNReal.pi : ENNReal) = ENNReal.ofReal Real.pi := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact congrArg ENNReal.ofReal rfl
    simp [Complex.volume_ball, hpi, ENNReal.ofReal_pow hε0.le,
      ENNReal.ofReal_mul Real.pi_nonneg, mul_comm]
  have hmeas_ann : MeasureTheory.volume
        {w : ℂ | ε / 2 < dist w 1 ∧ dist w 1 < ε} =
      ENNReal.ofReal ((3 * Real.pi / 4) * ε ^ 2) := by
    have hset : {w : ℂ | ε / 2 < dist w 1 ∧ dist w 1 < ε} =
        Metric.ball (1 : ℂ) ε \ Metric.closedBall (1 : ℂ) (ε / 2) := by
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_diff, Metric.mem_ball,
        Metric.mem_closedBall, not_le]
      constructor
      · intro h
        exact ⟨h.2, h.1⟩
      · intro h
        exact ⟨h.2, h.1⟩
    have hsub : Metric.closedBall (1 : ℂ) (ε / 2) ⊆ Metric.ball (1 : ℂ) ε := by
      intro w hw
      rw [Metric.mem_closedBall] at hw
      rw [Metric.mem_ball]
      linarith
    have hpi : (NNReal.pi : ENNReal) = ENNReal.ofReal Real.pi := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact congrArg ENNReal.ofReal rfl
    have hvol_closed : MeasureTheory.volume (Metric.closedBall (1 : ℂ) (ε / 2)) =
        ENNReal.ofReal (Real.pi * (ε / 2) ^ 2) := by
      simp [Complex.volume_closedBall, hpi,
        ENNReal.ofReal_pow (by linarith : (0 : ℝ) ≤ ε / 2),
        ENNReal.ofReal_mul Real.pi_nonneg, mul_comm]
    rw [hset, MeasureTheory.measure_sdiff hsub
      (MeasurableSet.nullMeasurableSet measurableSet_closedBall)
      (by rw [hvol_closed]; exact ENNReal.ofReal_ne_top), hvol_ball, hvol_closed]
    rw [← ENNReal.ofReal_sub _ (by positivity : (0 : ℝ) ≤ Real.pi * (ε / 2) ^ 2)]
    congr 1
    ring
  have hmeas_set : MeasurableSet {w : ℂ | ε / 2 < dist w 1 ∧ dist w 1 < ε} := by
    rw [show {w : ℂ | ε / 2 < dist w 1 ∧ dist w 1 < ε} =
        {w : ℂ | ε / 2 < dist w 1} ∩ {w : ℂ | dist w 1 < ε} from rfl]
    exact (measurableSet_lt measurable_const
      (by fun_prop : Measurable (fun w : ℂ => dist w 1))).inter
      (measurableSet_lt (by fun_prop : Measurable (fun w : ℂ => dist w 1))
        measurable_const)
  constructor
  · have hnorm_eq : ‖∫ w in Metric.ball (1 : ℂ) ε,
        L w * starRingEnd ℂ (L (2 - w))‖ =
        ‖(-1 : ℂ) ^ n * ∫ w in Metric.ball (1 : ℂ) ε,
          L w * starRingEnd ℂ (L (2 - w))‖ := by
      rw [norm_mul, norm_pow]
      simp
    rw [hnorm_eq]
    refine le_trans ?_ (le_trans (le_abs_self _)
      (Complex.abs_re_le_norm _))
    have hmul_int : (-1 : ℂ) ^ n * ∫ w in Metric.ball (1 : ℂ) ε,
        L w * starRingEnd ℂ (L (2 - w)) =
        ∫ w in Metric.ball (1 : ℂ) ε,
          (-1 : ℂ) ^ n * (L w * starRingEnd ℂ (L (2 - w))) :=
      (MeasureTheory.integral_const_mul _ _).symm
    rw [hmul_int]
    have hre_int : (∫ w in Metric.ball (1 : ℂ) ε,
        (-1 : ℂ) ^ n * (L w * starRingEnd ℂ (L (2 - w)))).re =
        ∫ w in Metric.ball (1 : ℂ) ε,
          ((-1 : ℂ) ^ n * (L w * starRingEnd ℂ (L (2 - w)))).re := by
      have hint : MeasureTheory.Integrable
          (fun w : ℂ => (-1 : ℂ) ^ n *
            (L w * starRingEnd ℂ (L (2 - w))))
          (MeasureTheory.volume.restrict (Metric.ball (1 : ℂ) ε)) :=
        hF_int.const_mul _
      exact (integral_re hint).symm
    rw [hre_int]
    have hφ_nonneg : ∀ w : ℂ, w ∈ Metric.ball (1 : ℂ) ε →
        0 ≤ ((-1 : ℂ) ^ n * (L w * starRingEnd ℂ (L (2 - w)))).re := by
      intro w hw
      rw [Metric.mem_ball] at hw
      rw [hkey w (lt_trans hw hεδ1)]
      have hre : (((dist w 1 ^ (2 * n) : ℝ) : ℂ) *
          (g w * starRingEnd ℂ (g (2 - w)))).re =
          dist w 1 ^ (2 * n) * (g w * starRingEnd ℂ (g (2 - w))).re := by
        exact Complex.re_ofReal_mul _ _
      rw [hre]
      exact mul_nonneg (by positivity)
        (le_trans (by positivity : (0 : ℝ) ≤ ‖g 1‖ ^ 2 / 2)
          (hRe_g w (lt_trans hw hεδ1)))
    have hsubset : {w : ℂ | ε / 2 < dist w 1 ∧ dist w 1 < ε} ⊆
        Metric.ball (1 : ℂ) ε := by
      intro w hw
      rw [Metric.mem_ball]
      exact hw.2
    have hstep1 : ∫ w in {w : ℂ | ε / 2 < dist w 1 ∧ dist w 1 < ε},
          ((-1 : ℂ) ^ n * (L w * starRingEnd ℂ (L (2 - w)))).re ≤
        ∫ w in Metric.ball (1 : ℂ) ε,
          ((-1 : ℂ) ^ n * (L w * starRingEnd ℂ (L (2 - w)))).re :=
      MeasureTheory.setIntegral_mono_set hφ_int
        ((MeasureTheory.ae_restrict_iff' measurableSet_ball).mpr
          (Filter.Eventually.of_forall (fun w hw => hφ_nonneg w hw)))
        (Filter.Eventually.of_forall (fun w hw => hsubset hw))
    refine le_trans ?_ hstep1
    have hκ : ∀ w : ℂ, w ∈ {w : ℂ | ε / 2 < dist w 1 ∧ dist w 1 < ε} →
        (ε / 2) ^ (2 * n) * (‖g 1‖ ^ 2 / 2) ≤
          ((-1 : ℂ) ^ n * (L w * starRingEnd ℂ (L (2 - w)))).re := by
      intro w hw
      rw [hkey w (lt_trans hw.2 hεδ1)]
      have hre : (((dist w 1 ^ (2 * n) : ℝ) : ℂ) *
          (g w * starRingEnd ℂ (g (2 - w)))).re =
          dist w 1 ^ (2 * n) * (g w * starRingEnd ℂ (g (2 - w))).re := by
        exact Complex.re_ofReal_mul _ _
      rw [hre]
      refine mul_le_mul ?_ (hRe_g w (lt_trans hw.2 hεδ1))
        (by positivity) (by positivity)
      exact pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ ε / 2) hw.1.le _
    have hstep2 : ∫ _w in {w : ℂ | ε / 2 < dist w 1 ∧ dist w 1 < ε},
          (ε / 2) ^ (2 * n) * (‖g 1‖ ^ 2 / 2) ≤
        ∫ w in {w : ℂ | ε / 2 < dist w 1 ∧ dist w 1 < ε},
          ((-1 : ℂ) ^ n * (L w * starRingEnd ℂ (L (2 - w)))).re := by
      refine MeasureTheory.setIntegral_mono_on ?_
        (hφ_int.mono_set hsubset) hmeas_set hκ
      exact MeasureTheory.integrableOn_const (by simp [hmeas_ann])
    refine le_trans ?_ hstep2
    rw [MeasureTheory.setIntegral_const]
    simp only [MeasureTheory.Measure.real, hmeas_ann,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (3 * Real.pi / 4) * ε ^ 2)]
    have hpow : ε ^ (2 * n + 2) = ε ^ (2 * n) * ε ^ 2 := by
      rw [pow_add]
    rw [hpow, smul_eq_mul]
    have hdiv_pow : (ε / 2) ^ (2 * n) = ε ^ (2 * n) / 2 ^ (2 * n) := by
      rw [div_pow]
    rw [hdiv_pow]
    have h2ne : (2 : ℝ) ^ (2 * n) ≠ 0 := by positivity
    have heq : (3 * Real.pi / 4) * (‖g 1‖ ^ 2 / 2) / 2 ^ (2 * n) *
          (ε ^ (2 * n) * ε ^ 2) =
        (3 * Real.pi / 4) * ε ^ 2 *
          (ε ^ (2 * n) / 2 ^ (2 * n) * (‖g 1‖ ^ 2 / 2)) := by
      field_simp
    exact le_of_eq heq
  · refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) ?_
    have hstep : ∫ w in Metric.ball (1 : ℂ) ε,
          ‖L w * starRingEnd ℂ (L (2 - w))‖ ≤
        ∫ _w in Metric.ball (1 : ℂ) ε,
          ε ^ (2 * n) * (‖g 1‖ + 1) ^ 2 := by
      refine MeasureTheory.setIntegral_mono_on
        hF_int.norm ?_ measurableSet_ball (fun w hw => hFnorm w hw)
      exact MeasureTheory.integrableOn_const (by simp [hvol_ball])
    refine le_trans hstep ?_
    rw [MeasureTheory.setIntegral_const]
    simp only [MeasureTheory.Measure.real, hvol_ball,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ Real.pi * ε ^ 2)]
    rw [smul_eq_mul]
    have hpow : ε ^ (2 * n + 2) = ε ^ (2 * n) * ε ^ 2 := by
      rw [pow_add]
    rw [hpow]
    ring_nf
    exact le_refl _
theorem Conjectures.CenterManuscripts.RankWeakFromConnectedDiscAntipodalCorrelation : ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ w : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L w ≠ 0) ∧ AnalyticAt ℂ L 1 ∧ (∀ k : ℤ, (k < (Module.finrank ℤ E.toAffine.Point : ℤ) → ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ‖∫ w in Metric.ball (1 : ℂ) ε, L w * starRingEnd ℂ (L (2 - w))‖ ≤ ε ^ (2 * k + 3)) ∧ ((Module.finrank ℤ E.toAffine.Point : ℤ) < k → ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε ^ (2 * k + 1) ≤ ‖∫ w in Metric.ball (1 : ℂ) ε, L w * starRingEnd ℂ (L (2 - w))‖)) ∧ ∃ L' : ℂ → ℂ, Meromorphic L' ∧ ∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) → ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point) := by
  intro h E hE
  haveI := hE
  obtain ⟨L, U, hUopen, hUconn, h1U, ⟨s0, hs0U, hs0re⟩, hLmero, hLagree, hLne, hLana,
    hcorr, L', hL'mero, hL'agree⟩ := h E
  have htop : analyticOrderAt L 1 ≠ ⊤ := by
    rw [ne_eq, analyticOrderAt_eq_top]
    intro hzero
    obtain ⟨w, hw1, hw2⟩ :=
      (hLne.and (hzero.filter_mono nhdsWithin_le_nhds)).exists
    exact hw1 hw2
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
  obtain ⟨g, hgana, hg1, hLg⟩ := hLana.analyticOrderAt_eq_natCast.mp hn.symm
  obtain ⟨c0, C, hc0, hC, hV⟩ := discAntipodalCorrelationBound hgana hg1 hLg
  have hsmall : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ε < c0 ∧ ε < C⁻¹ := by
    refine Metric.mem_nhdsWithin_iff.mpr
      ⟨min c0 C⁻¹, lt_min hc0 (inv_pos.mpr hC), fun ε hεmem => ?_⟩
    obtain ⟨hεδ, hεpos⟩ := hεmem
    have hε0 : 0 < ε := hεpos
    have hεlt : ε < min c0 C⁻¹ := by
      have hεδist : dist ε 0 < min c0 C⁻¹ := hεδ
      rw [dist_zero_right, Real.norm_of_nonneg (le_of_lt hε0)] at hεδist
      exact hεδist
    exact ⟨lt_of_lt_of_le hεlt (min_le_left c0 C⁻¹),
      lt_of_lt_of_le hεlt (min_le_right c0 C⁻¹)⟩
  have hnr : n = Module.finrank ℤ E.toAffine.Point := by
    rcases lt_trichotomy n (Module.finrank ℤ E.toAffine.Point) with hlt | heq | hgt
    · exfalso
      have hk : (n : ℤ) < (Module.finrank ℤ E.toAffine.Point : ℤ) := by
        exact_mod_cast hlt
      have hfalse : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), False := by
        filter_upwards [self_mem_nhdsWithin, (hcorr (n : ℤ)).1 hk, hV,
          hsmall] with ε hεpos hε1 hε2 hε3
        have hε0 : 0 < ε := hεpos
        have hthr : ε ^ (2 * (n : ℤ) + 3) = ε ^ (2 * n + 3) := by
          have hexp : 2 * (n : ℤ) + 3 = ((2 * n + 3 : ℕ) : ℤ) := by
            push_cast
            ring
          rw [hexp, zpow_natCast]
        rw [hthr] at hε1
        have hle : c0 * ε ^ (2 * n + 2) ≤ ε ^ (2 * n + 3) :=
          le_trans hε2.1 hε1
        have hpow_pos : (0 : ℝ) < ε ^ (2 * n + 2) := by positivity
        have hfactor : ε ^ (2 * n + 3) = ε * ε ^ (2 * n + 2) := by
          rw [pow_succ]
          ring
        rw [hfactor] at hle
        have hc0le : c0 ≤ ε := by
          exact le_of_mul_le_mul_right hle hpow_pos
        linarith [hε3.1]
      obtain ⟨ε, hε⟩ := hfalse.exists
      exact hε.elim
    · exact heq
    · exfalso
      have hk : (Module.finrank ℤ E.toAffine.Point : ℤ) < (n : ℤ) := by
        exact_mod_cast hgt
      have hfalse : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), False := by
        filter_upwards [self_mem_nhdsWithin, (hcorr (n : ℤ)).2 hk, hV,
          hsmall] with ε hεpos hε1 hε2 hε3
        have hε0 : 0 < ε := hεpos
        have hthr : ε ^ (2 * (n : ℤ) + 1) = ε ^ (2 * n + 1) := by
          have hexp : 2 * (n : ℤ) + 1 = ((2 * n + 1 : ℕ) : ℤ) := by
            push_cast
            ring
          rw [hexp, zpow_natCast]
        rw [hthr] at hε1
        have hle : ε ^ (2 * n + 1) ≤ C * ε ^ (2 * n + 2) :=
          le_trans hε1 hε2.2
        have hpow_pos : (0 : ℝ) < ε ^ (2 * n + 1) := by positivity
        have hfactor : ε ^ (2 * n + 2) = ε * ε ^ (2 * n + 1) := by
          rw [pow_succ]
          ring
        rw [hfactor] at hle
        have hCle : (1 : ℝ) ≤ C * ε := by
          have hle2 : 1 * ε ^ (2 * n + 1) ≤ (C * ε) * ε ^ (2 * n + 1) := by
            calc 1 * ε ^ (2 * n + 1) = ε ^ (2 * n + 1) := by ring
              _ ≤ C * (ε * ε ^ (2 * n + 1)) := hle
              _ = (C * ε) * ε ^ (2 * n + 1) := by ring
          exact le_of_mul_le_mul_right hle2 hpow_pos
        have hCε : C * ε < 1 := by
          have h := mul_lt_mul_of_pos_left hε3.2 hC
          rwa [mul_inv_cancel₀ (ne_of_gt hC)] at h
        linarith
      obtain ⟨ε, hε⟩ := hfalse.exists
      exact hε.elim
  have hdiff_mero : MeromorphicOn (L - L') U :=
    hLmero.sub hL'mero.meromorphicOn
  have htop_s0 : meromorphicOrderAt (L - L') s0 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have hre_event : ∀ᶠ z : ℂ in nhds s0, 3 / 2 < z.re :=
      (Complex.continuous_re.tendsto s0).eventually (eventually_gt_nhds hs0re)
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (hUopen.mem_nhds hs0U),
      hre_event.filter_mono nhdsWithin_le_nhds] with z hzU hzre
    simp [Pi.sub_apply, hLagree z hzU hzre, hL'agree z hzre]
  have htop_1 : meromorphicOrderAt (L - L') 1 = ⊤ :=
    hdiff_mero.meromorphicOrderAt_eq_top_of_isPreconnected
      hUconn.isPreconnected hs0U h1U htop_s0
  have heq_punct : L =ᶠ[nhdsWithin (1 : ℂ) {1}ᶜ] L' := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp htop_1] with z hz
    have hz' : L z - L' z = 0 := by simpa [Pi.sub_apply] using hz
    exact sub_eq_zero.mp hz'
  refine ⟨L', ⟨hL'mero, hL'agree⟩, ?_⟩
  rw [← meromorphicOrderAt_congr heq_punct, hLana.meromorphicOrderAt_eq, ← hn]
  simp [hnr]
