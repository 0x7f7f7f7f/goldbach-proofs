import Mathlib
theorem annulusLogProximityBound {L g : ℂ → ℂ} {n : ℕ} (hgana : AnalyticAt ℂ g 1)
    (hg1 : g 1 ≠ 0) (hLg : L =ᶠ[nhds 1] fun z : ℂ => (z - 1) ^ n • g z)
    (hLne : ∀ᶠ w : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L w ≠ 0) :
    ∃ C : ℝ, ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ENNReal.ofReal ((3 * Real.pi / 4) * ε ^ 2 *
          ((n : ℝ) * Real.log (1 / ε) - C)) ≤
        MeasureTheory.lintegral (MeasureTheory.volume.restrict
          {w : ℂ | ε / 2 < dist w 1 ∧ dist w 1 < ε})
          (fun w : ℂ => ENNReal.ofReal (-Real.log ‖L w‖)) ∧
      MeasureTheory.lintegral (MeasureTheory.volume.restrict
          {w : ℂ | ε / 2 < dist w 1 ∧ dist w 1 < ε})
          (fun w : ℂ => ENNReal.ofReal (-Real.log ‖L w‖)) ≤
        ENNReal.ofReal ((3 * Real.pi / 4) * ε ^ 2 *
          ((n : ℝ) * Real.log (1 / ε) + C)) := by
  refine ⟨|Real.log ‖g 1‖| + 1 + (n : ℝ) * Real.log 2, ?_⟩
  have hg_event : ∀ᶠ w : ℂ in nhds (1 : ℂ), AnalyticAt ℂ g w :=
    hgana.eventually_analyticAt
  have hg_ne_event : ∀ᶠ w : ℂ in nhds (1 : ℂ), g w ≠ 0 :=
    hgana.continuousAt.eventually_ne hg1
  have hlog_event : ∀ᶠ w : ℂ in nhds (1 : ℂ),
      |Real.log ‖g w‖| ≤ |Real.log ‖g 1‖| + 1 := by
    have hcont : ContinuousAt (fun w : ℂ => Real.log ‖g w‖) 1 :=
      hgana.continuousAt.norm.log (norm_ne_zero_iff.mpr hg1)
    have hmem := hcont (Metric.ball_mem_nhds (Real.log ‖g 1‖)
      (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hmem] with w hw
    have hw' : |Real.log ‖g w‖ - Real.log ‖g 1‖| < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] using hw
    have htri := abs_abs_sub_abs_le_abs_sub (Real.log ‖g w‖) (Real.log ‖g 1‖)
    have hle : |Real.log ‖g w‖| - |Real.log ‖g 1‖| ≤
        |Real.log ‖g w‖ - Real.log ‖g 1‖| :=
      le_trans (le_abs_self _) htri
    linarith [le_of_lt hw', hle]
  have hLeq_event : ∀ᶠ w : ℂ in nhds (1 : ℂ),
      L =ᶠ[nhds w] fun z : ℂ => (z - 1) ^ n • g z :=
    Filter.EventuallyEq.eventuallyEq_nhds hLg
  obtain ⟨δ1, hδ1pos, hδ1⟩ := Metric.eventually_nhds_iff.mp
    ((hg_event.and hg_ne_event).and (hlog_event.and hLeq_event))
  obtain ⟨δ2, hδ2pos, hδ2⟩ := Metric.mem_nhdsWithin_iff.mp hLne
  set δ : ℝ := min (min δ1 δ2) 1 with hδdef
  have hδpos : 0 < δ := lt_min (lt_min hδ1pos hδ2pos) one_pos
  refine Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδpos, fun ε hεmem => ?_⟩
  obtain ⟨hεδ, hεpos⟩ := hεmem
  have hε0 : 0 < ε := hεpos
  have hεδ' : ε < δ := by
    have hεδist : dist ε 0 < δ := hεδ
    rw [dist_zero_right, Real.norm_of_nonneg (le_of_lt hε0)] at hεδist
    exact hεδist
  have hε1 : ε < 1 := lt_of_lt_of_le hεδ' (min_le_right (min δ1 δ2) 1)
  have hεδ1 : ε < δ1 :=
    lt_of_lt_of_le hεδ' (le_trans (min_le_left (min δ1 δ2) 1) (min_le_left δ1 δ2))
  have hlogε : Real.log (1 / ε) = -Real.log ε := by
    rw [one_div, Real.log_inv]
  have hlog2nn : (0 : ℝ) ≤ Real.log 2 :=
    Real.log_nonneg (by norm_num)
  have hpoint : ∀ w : ℂ, ε / 2 < dist w 1 → dist w 1 < ε →
      ENNReal.ofReal ((n : ℝ) * Real.log (1 / ε) -
          (|Real.log ‖g 1‖| + 1 + (n : ℝ) * Real.log 2)) ≤
        ENNReal.ofReal (-Real.log ‖L w‖) ∧
      ENNReal.ofReal (-Real.log ‖L w‖) ≤
        ENNReal.ofReal ((n : ℝ) * Real.log (1 / ε) +
          (|Real.log ‖g 1‖| + 1 + (n : ℝ) * Real.log 2)) := by
    intro w hw_low hw_high
    have hdpos : 0 < dist w 1 := lt_trans (by linarith) hw_low
    obtain ⟨⟨hgw_ana, hgw_ne⟩, hlogw, hLeq⟩ :=
      hδ1 (y := w) (lt_trans hw_high hεδ1)
    have hLw : L w = (w - 1) ^ n * g w := by
      have heq := hLeq.eq_of_nhds
      simpa [smul_eq_mul] using heq
    have hnormw : ‖w - 1‖ = dist w 1 := by
      rw [dist_eq_norm]
    have hlogL : Real.log ‖L w‖ =
        (n : ℝ) * Real.log (dist w 1) + Real.log ‖g w‖ := by
      rw [hLw, norm_mul, norm_pow, hnormw,
        Real.log_mul (pow_ne_zero n (ne_of_gt hdpos)) (norm_ne_zero_iff.mpr hgw_ne),
        Real.log_pow]
    have hneg : -Real.log ‖L w‖ =
        (n : ℝ) * (-Real.log (dist w 1)) - Real.log ‖g w‖ := by
      rw [hlogL]
      ring
    have hlogr1 : Real.log (1 / ε) ≤ -Real.log (dist w 1) := by
      have hle : Real.log (dist w 1) ≤ Real.log ε :=
        Real.log_le_log hdpos hw_high.le
      linarith [hle]
    have hlogr2 : -Real.log (dist w 1) ≤ Real.log (1 / ε) + Real.log 2 := by
      have hle : Real.log (ε / 2) ≤ Real.log (dist w 1) :=
        Real.log_le_log (by linarith) hw_low.le
      have hdiv : Real.log (ε / 2) = Real.log ε - Real.log 2 :=
        Real.log_div (ne_of_gt hε0) (by norm_num)
      linarith [hle]
    have hmul1 : (n : ℝ) * Real.log (1 / ε) ≤
        (n : ℝ) * (-Real.log (dist w 1)) :=
      mul_le_mul_of_nonneg_left hlogr1 (Nat.cast_nonneg n)
    have hmul2 : (n : ℝ) * (-Real.log (dist w 1)) ≤
        (n : ℝ) * Real.log (1 / ε) + (n : ℝ) * Real.log 2 := by
      have hle := mul_le_mul_of_nonneg_left hlogr2 (Nat.cast_nonneg n)
      have heq : (n : ℝ) * (Real.log (1 / ε) + Real.log 2) =
          (n : ℝ) * Real.log (1 / ε) + (n : ℝ) * Real.log 2 := by ring
      rwa [heq] at hle
    have hg_lo : -(|Real.log ‖g 1‖| + 1) ≤ -Real.log ‖g w‖ := by
      have h1 : -|Real.log ‖g w‖| ≤ Real.log ‖g w‖ := neg_abs_le _
      linarith [h1, le_abs_self (Real.log ‖g w‖), hlogw]
    have hg_hi : -Real.log ‖g w‖ ≤ |Real.log ‖g 1‖| + 1 := by
      have h1 : -Real.log ‖g w‖ ≤ |Real.log ‖g w‖| := neg_le_abs _
      linarith [h1, hlogw]
    have hnlog2 : (0 : ℝ) ≤ (n : ℝ) * Real.log 2 :=
      mul_nonneg (Nat.cast_nonneg n) hlog2nn
    constructor
    · apply ENNReal.ofReal_le_ofReal
      rw [hneg]
      linarith [hmul1, hg_lo, hnlog2]
    · apply ENNReal.ofReal_le_ofReal
      rw [hneg]
      linarith [hmul2, hg_hi]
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
    have hvol_ball : MeasureTheory.volume (Metric.ball (1 : ℂ) ε) =
        ENNReal.ofReal (Real.pi * ε ^ 2) := by
      simp [Complex.volume_ball, hpi, ENNReal.ofReal_pow hε0.le,
        ENNReal.ofReal_mul Real.pi_nonneg, mul_comm]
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
  have hconst_ann : ∀ c : ℝ,
      MeasureTheory.lintegral (MeasureTheory.volume.restrict
          {w : ℂ | ε / 2 < dist w 1 ∧ dist w 1 < ε})
          (fun _ : ℂ => ENNReal.ofReal c) =
        ENNReal.ofReal ((3 * Real.pi / 4) * ε ^ 2 * c) := by
    intro c
    rw [MeasureTheory.lintegral_const, MeasureTheory.Measure.restrict_apply_univ,
      hmeas_ann, mul_comm (ENNReal.ofReal c),
      ← ENNReal.ofReal_mul (by positivity :
        (0 : ℝ) ≤ (3 * Real.pi / 4) * ε ^ 2)]
  have hmeas_set : MeasurableSet {w : ℂ | ε / 2 < dist w 1 ∧ dist w 1 < ε} := by
    rw [show {w : ℂ | ε / 2 < dist w 1 ∧ dist w 1 < ε} =
        {w : ℂ | ε / 2 < dist w 1} ∩ {w : ℂ | dist w 1 < ε} from rfl]
    exact (measurableSet_lt measurable_const
      (by fun_prop : Measurable (fun w : ℂ => dist w 1))).inter
      (measurableSet_lt (by fun_prop : Measurable (fun w : ℂ => dist w 1))
        measurable_const)
  constructor
  · rw [← hconst_ann]
    exact MeasureTheory.lintegral_mono_ae (by
      rw [MeasureTheory.ae_restrict_iff' hmeas_set]
      exact Filter.Eventually.of_forall (fun w hw =>
        (hpoint w hw.1 hw.2).1))
  · rw [← hconst_ann]
    exact MeasureTheory.lintegral_mono_ae (by
      rw [MeasureTheory.ae_restrict_iff' hmeas_set]
      exact Filter.Eventually.of_forall (fun w hw =>
        (hpoint w hw.1 hw.2).2))
theorem Conjectures.CenterManuscripts.RankWeakFromConnectedAnnulusLogProximityArea : ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ w : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L w ≠ 0) ∧ AnalyticAt ℂ L 1 ∧ (∀ k : ℤ, (k < (Module.finrank ℤ E.toAffine.Point : ℤ) → ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ENNReal.ofReal ((3 * Real.pi / 4) * ε ^ 2 * (((k : ℝ) + 1 / 2) * Real.log (1 / ε))) ≤ MeasureTheory.lintegral (MeasureTheory.volume.restrict {w : ℂ | ε / 2 < dist w 1 ∧ dist w 1 < ε}) (fun w : ℂ => ENNReal.ofReal (-Real.log ‖L w‖))) ∧ ((Module.finrank ℤ E.toAffine.Point : ℤ) < k → ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), MeasureTheory.lintegral (MeasureTheory.volume.restrict {w : ℂ | ε / 2 < dist w 1 ∧ dist w 1 < ε}) (fun w : ℂ => ENNReal.ofReal (-Real.log ‖L w‖)) ≤ ENNReal.ofReal ((3 * Real.pi / 4) * ε ^ 2 * (((k : ℝ) - 1 / 2) * Real.log (1 / ε))))) ∧ ∃ L' : ℂ → ℂ, Meromorphic L' ∧ ∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) → ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point) := by
  intro h E hE
  haveI := hE
  obtain ⟨L, U, hUopen, hUconn, h1U, ⟨s0, hs0U, hs0re⟩, hLmero, hLagree, hLne, hLana,
    hprox, L', hL'mero, hL'agree⟩ := h E
  have htop : analyticOrderAt L 1 ≠ ⊤ := by
    rw [ne_eq, analyticOrderAt_eq_top]
    intro hzero
    obtain ⟨w, hw1, hw2⟩ :=
      (hLne.and (hzero.filter_mono nhdsWithin_le_nhds)).exists
    exact hw1 hw2
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
  obtain ⟨g, hgana, hg1, hLg⟩ := hLana.analyticOrderAt_eq_natCast.mp hn.symm
  obtain ⟨C, hV⟩ := annulusLogProximityBound hgana hg1 hLg hLne
  have hloglarge : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      2 * C + 2 < Real.log (1 / ε) ∧ 0 < Real.log (1 / ε) := by
    refine Metric.mem_nhdsWithin_iff.mpr
      ⟨min (Real.exp (-(2 * C + 2))) 1,
        lt_min (Real.exp_pos _) one_pos, fun ε hεmem => ?_⟩
    obtain ⟨hεδ, hεpos⟩ := hεmem
    have hε0 : 0 < ε := hεpos
    have hεlt : ε < Real.exp (-(2 * C + 2)) := by
      have hεδist : dist ε 0 < min (Real.exp (-(2 * C + 2))) 1 := hεδ
      rw [dist_zero_right, Real.norm_of_nonneg (le_of_lt hε0)] at hεδist
      exact lt_of_lt_of_le hεδist (min_le_left _ _)
    have hεlt1 : ε < 1 := by
      have hεδist : dist ε 0 < min (Real.exp (-(2 * C + 2))) 1 := hεδ
      rw [dist_zero_right, Real.norm_of_nonneg (le_of_lt hε0)] at hεδist
      exact lt_of_lt_of_le hεδist (min_le_right _ _)
    have hloglt : Real.log ε < -(2 * C + 2) := by
      have hlt := Real.log_lt_log hε0 hεlt
      rwa [Real.log_exp] at hlt
    have hlogeq : Real.log (1 / ε) = -Real.log ε := by
      rw [one_div, Real.log_inv]
    constructor
    · rw [hlogeq]
      linarith
    · rw [hlogeq]
      have hle : Real.log ε < Real.log 1 := Real.log_lt_log hε0 hεlt1
      rw [Real.log_one] at hle
      linarith
  have hnr : n = Module.finrank ℤ E.toAffine.Point := by
    rcases lt_trichotomy n (Module.finrank ℤ E.toAffine.Point) with hlt | heq | hgt
    · exfalso
      have hk : (n : ℤ) < (Module.finrank ℤ E.toAffine.Point : ℤ) := by
        exact_mod_cast hlt
      have hfalse : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), False := by
        filter_upwards [self_mem_nhdsWithin, (hprox (n : ℤ)).1 hk, hV,
          hloglarge] with ε hεpos hε1 hε2 hε3
        have hε0 : 0 < ε := hεpos
        have hA : (0 : ℝ) < (3 * Real.pi / 4) * ε ^ 2 := by positivity
        have hltE : ENNReal.ofReal ((3 * Real.pi / 4) * ε ^ 2 *
              ((n : ℝ) * Real.log (1 / ε) + C)) <
            ENNReal.ofReal ((3 * Real.pi / 4) * ε ^ 2 *
              ((((n : ℤ) : ℝ) + 1 / 2) * Real.log (1 / ε))) := by
          rw [ENNReal.ofReal_lt_ofReal_iff (mul_pos hA (mul_pos (by
            push_cast
            positivity) hε3.2))]
          apply mul_lt_mul_of_pos_left _ hA
          push_cast
          nlinarith [hε3.1, hε3.2]
        exact (not_le.mpr hltE) (le_trans hε1 hε2.2)
      obtain ⟨ε, hε⟩ := hfalse.exists
      exact hε.elim
    · exact heq
    · exfalso
      have hk : (Module.finrank ℤ E.toAffine.Point : ℤ) < (n : ℤ) := by
        exact_mod_cast hgt
      have hfalse : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), False := by
        filter_upwards [self_mem_nhdsWithin, (hprox (n : ℤ)).2 hk, hV,
          hloglarge] with ε hεpos hε1 hε2 hε3
        have hε0 : 0 < ε := hεpos
        have hA : (0 : ℝ) < (3 * Real.pi / 4) * ε ^ 2 := by positivity
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
          have h1 : 1 ≤ n := by omega
          exact_mod_cast h1
        have hltE : ENNReal.ofReal ((3 * Real.pi / 4) * ε ^ 2 *
              ((((n : ℤ) : ℝ) - 1 / 2) * Real.log (1 / ε))) <
            ENNReal.ofReal ((3 * Real.pi / 4) * ε ^ 2 *
              ((n : ℝ) * Real.log (1 / ε) - C)) := by
          rw [ENNReal.ofReal_lt_ofReal_iff (by
            apply mul_pos hA
            nlinarith [hε3.1, hε3.2, hn1] :
            (0 : ℝ) < (3 * Real.pi / 4) * ε ^ 2 *
              ((n : ℝ) * Real.log (1 / ε) - C))]
          apply mul_lt_mul_of_pos_left _ hA
          push_cast
          nlinarith [hε3.1, hε3.2]
        exact (not_le.mpr hltE) (le_trans hε2.1 hε1)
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
