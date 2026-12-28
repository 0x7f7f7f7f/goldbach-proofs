import Mathlib

theorem Conjectures.CenterManuscripts.RankWeakFromConnectedCriticalSegmentLogMean : (((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ s in nhdsWithin (1 : ℂ) {1}ᶜ, L s ≠ 0) ∧ Filter.Tendsto (fun ε : ℝ => (∫ t in ε..(2 * ε), Real.log ‖L (1 + (t : ℂ) * Complex.I)‖) / (ε * Real.log ε)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Module.finrank ℤ E.toAffine.Point : ℝ))) ∧ (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s)))) → ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point)) := by
  intro h
  obtain ⟨hsrc, hglob⟩ := h
  intro E hE
  obtain ⟨L, U, hUopen, hUconn, h1U, ⟨s0, hs0U, hs0re⟩, hLmer, hLagree, hLne, hlim⟩ := hsrc E
  obtain ⟨L2, hL2mer, hL2agree⟩ := hglob E
  refine ⟨L2, ⟨hL2mer, hL2agree⟩, ?_⟩
  have hdiff : MeromorphicOn (L - L2) U := hLmer.sub hL2mer.meromorphicOn
  have htop0 : meromorphicOrderAt (L - L2) s0 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have hev : ∀ᶠ z in nhds s0, (L - L2) z = 0 := by
      filter_upwards [hUopen.mem_nhds hs0U, (Complex.continuous_re.tendsto s0).eventually (eventually_gt_nhds hs0re)] with z hzU hzre
      rw [Pi.sub_apply, hLagree z hzU hzre, hL2agree z hzre, sub_self]
    exact hev.filter_mono nhdsWithin_le_nhds
  have htop1 : meromorphicOrderAt (L - L2) 1 = ⊤ :=
    hdiff.meromorphicOrderAt_eq_top_of_isPreconnected hUconn.isPreconnected hs0U h1U htop0
  have hEq : L =ᶠ[nhdsWithin (1 : ℂ) {1}ᶜ] L2 := by
    have h0 := meromorphicOrderAt_eq_top_iff.mp htop1
    filter_upwards [h0] with z hz
    rw [Pi.sub_apply, sub_eq_zero] at hz
    exact hz
  have horder2 : meromorphicOrderAt L2 1 = meromorphicOrderAt L 1 :=
    (meromorphicOrderAt_congr hEq).symm
  have hLmerAt : MeromorphicAt L 1 := hLmer 1 h1U
  have hne_top : meromorphicOrderAt L 1 ≠ ⊤ :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hLmerAt).mpr hLne
  obtain ⟨g, hg_an, hg_ne, hg_eq⟩ := (meromorphicOrderAt_ne_top_iff hLmerAt).mp hne_top
  set n : ℤ := (meromorphicOrderAt L 1).untop₀ with hn_def
  have horder : meromorphicOrderAt L 1 = (n : WithTop ℤ) :=
    (WithTop.coe_untop₀_of_ne_top hne_top).symm
  have hc : 0 < ‖g 1‖ := norm_pos_iff.mpr hg_ne
  obtain ⟨V, hVopen, h1V, hVsub⟩ := mem_nhdsWithin.mp hg_eq
  have hgood : ∀ᶠ w in nhds (1 : ℂ), w ∈ V ∧ AnalyticAt ℂ g w ∧ ‖g 1‖ / 2 < ‖g w‖ ∧ ‖g w‖ < 2 * ‖g 1‖ := by
    have hgt : ∀ᶠ w in nhds (1 : ℂ), ‖g 1‖ / 2 < ‖g w‖ :=
      (hg_an.continuousAt.norm).eventually (eventually_gt_nhds (half_lt_self hc))
    have hlt : ∀ᶠ w in nhds (1 : ℂ), ‖g w‖ < 2 * ‖g 1‖ :=
      (hg_an.continuousAt.norm).eventually (eventually_lt_nhds (by linarith [hc] : ‖g 1‖ < 2 * ‖g 1‖))
    filter_upwards [hVopen.mem_nhds h1V, hg_an.eventually_analyticAt, hgt, hlt] with w hw1 hw2 hw3 hw4
    exact ⟨hw1, hw2, hw3, hw4⟩
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hgood
  have hdist_pt : ∀ t : ℝ, 0 < t → dist (1 + (t : ℂ) * Complex.I) 1 = t := by
    intro t ht
    have h1 : (1 + (t : ℂ) * Complex.I) - 1 = (t : ℂ) * Complex.I := by ring
    rw [dist_eq_norm, h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, Complex.norm_I, mul_one]
  have hpoint : ∀ (ε t : ℝ), 0 < ε → 2 * ε < δ → ε ≤ t → t ≤ 2 * ε →
      Real.log ‖L (1 + (t : ℂ) * Complex.I)‖ = (n : ℝ) * Real.log t + Real.log ‖g (1 + (t : ℂ) * Complex.I)‖ ∧
      Real.log (‖g 1‖ / 2) ≤ Real.log ‖g (1 + (t : ℂ) * Complex.I)‖ ∧
      Real.log ‖g (1 + (t : ℂ) * Complex.I)‖ ≤ Real.log (2 * ‖g 1‖) ∧
      ContinuousAt (fun u : ℝ => Real.log ‖g (1 + (u : ℂ) * Complex.I)‖) t := by
    intro ε t hεpos hεδ ht1 ht2
    have htpos : 0 < t := lt_of_lt_of_le hεpos ht1
    have hdist : dist (1 + (t : ℂ) * Complex.I) 1 < δ := by
      rw [hdist_pt t htpos]
      linarith
    obtain ⟨hwV, hw_an, hg_low, hg_high⟩ := hδ hdist
    have hw_ne : (1 + (t : ℂ) * Complex.I) ≠ 1 := by
      intro hw
      have hde := hdist_pt t htpos
      rw [hw, dist_self] at hde
      exact htpos.ne' hde.symm
    have hw_eq : L (1 + (t : ℂ) * Complex.I) = ((1 + (t : ℂ) * Complex.I) - 1) ^ n * g (1 + (t : ℂ) * Complex.I) := by
      have hmem := hVsub ⟨hwV, by simpa using hw_ne⟩
      simp only [Set.mem_setOf_eq, smul_eq_mul] at hmem
      exact hmem
    have hnorm_sub : ‖(1 + (t : ℂ) * Complex.I) - 1‖ = t := by
      have h1 : (1 + (t : ℂ) * Complex.I) - 1 = (t : ℂ) * Complex.I := by ring
      rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htpos, Complex.norm_I, mul_one]
    have hLnorm : ‖L (1 + (t : ℂ) * Complex.I)‖ = t ^ n * ‖g (1 + (t : ℂ) * Complex.I)‖ := by
      rw [hw_eq, norm_mul, norm_zpow, hnorm_sub]
    have hgpos : 0 < ‖g (1 + (t : ℂ) * Complex.I)‖ := lt_trans (half_pos hc) hg_low
    have hcont : ContinuousAt (fun u : ℝ => Real.log ‖g (1 + (u : ℂ) * Complex.I)‖) t := by
      have hz_cont : ContinuousAt (fun u : ℝ => 1 + (u : ℂ) * Complex.I) t := by fun_prop
      have hg_cont : ContinuousAt (fun u : ℝ => ‖g (1 + (u : ℂ) * Complex.I)‖) t :=
        ContinuousAt.comp (f := fun u : ℝ => 1 + (u : ℂ) * Complex.I) (g := fun w : ℂ => ‖g w‖) hw_an.continuousAt.norm hz_cont
      exact hg_cont.log hgpos.ne'
    refine ⟨?_, ?_, ?_, hcont⟩
    · rw [hLnorm, Real.log_mul (zpow_pos htpos n).ne' hgpos.ne', Real.log_zpow]
    · exact Real.log_le_log (half_pos hc) hg_low.le
    · exact Real.log_le_log hgpos hg_high.le
  have hmean : ∀ ε : ℝ, 0 < ε → 2 * ε < δ →
      (n : ℝ) * (ε * Real.log ε + 2 * ε * Real.log 2 - ε) + ε * Real.log (‖g 1‖ / 2) ≤
        (∫ t in ε..(2 * ε), Real.log ‖L (1 + (t : ℂ) * Complex.I)‖) ∧
      (∫ t in ε..(2 * ε), Real.log ‖L (1 + (t : ℂ) * Complex.I)‖) ≤
        (n : ℝ) * (ε * Real.log ε + 2 * ε * Real.log 2 - ε) + ε * Real.log (2 * ‖g 1‖) := by
    intro ε hεpos hεδ
    have hεle : ε ≤ 2 * ε := by linarith
    have hmem : ∀ t : ℝ, t ∈ Set.uIcc ε (2 * ε) → ε ≤ t ∧ t ≤ 2 * ε := by
      intro t ht
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
      · constructor <;> linarith
    have hcont_g : ContinuousOn (fun t : ℝ => Real.log ‖g (1 + (t : ℂ) * Complex.I)‖) (Set.uIcc ε (2 * ε)) := by
      intro t ht
      obtain ⟨ht1, ht2⟩ := hmem t ht
      exact (hpoint ε t hεpos hεδ ht1 ht2).2.2.2.continuousWithinAt
    have hint_g : IntervalIntegrable (fun t : ℝ => Real.log ‖g (1 + (t : ℂ) * Complex.I)‖) MeasureTheory.volume ε (2 * ε) :=
      hcont_g.intervalIntegrable
    have hcont_log : ContinuousOn (fun t : ℝ => Real.log t) (Set.uIcc ε (2 * ε)) := by
      intro t ht
      obtain ⟨ht1, -⟩ := hmem t ht
      exact (Real.continuousAt_log (ne_of_gt (lt_of_lt_of_le hεpos ht1))).continuousWithinAt
    have hint_log : IntervalIntegrable (fun t : ℝ => (n : ℝ) * Real.log t) MeasureTheory.volume ε (2 * ε) :=
      hcont_log.intervalIntegrable.const_mul (n : ℝ)
    have hInt_eq : (∫ t in ε..(2 * ε), Real.log ‖L (1 + (t : ℂ) * Complex.I)‖) =
        (∫ t in ε..(2 * ε), ((n : ℝ) * Real.log t + Real.log ‖g (1 + (t : ℂ) * Complex.I)‖)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      obtain ⟨ht1, ht2⟩ := hmem t ht
      exact (hpoint ε t hεpos hεδ ht1 ht2).1
    have hInt_split : (∫ t in ε..(2 * ε), ((n : ℝ) * Real.log t + Real.log ‖g (1 + (t : ℂ) * Complex.I)‖)) =
        (n : ℝ) * (ε * Real.log ε + 2 * ε * Real.log 2 - ε) +
          (∫ t in ε..(2 * ε), Real.log ‖g (1 + (t : ℂ) * Complex.I)‖) := by
      rw [intervalIntegral.integral_add hint_log hint_g, intervalIntegral.integral_const_mul]
      congr 1
      have hlog_int : (∫ t in ε..(2 * ε), Real.log t) = ε * Real.log ε + 2 * ε * Real.log 2 - ε := by
        have hderiv : ∀ t ∈ Set.uIcc ε (2 * ε), HasDerivAt (fun u : ℝ => u * Real.log u - u) (Real.log t) t := by
          intro t ht
          obtain ⟨ht1, -⟩ := hmem t ht
          have htne : t ≠ 0 := ne_of_gt (lt_of_lt_of_le hεpos ht1)
          have h1 := ((hasDerivAt_id t).mul (Real.hasDerivAt_log htne)).sub (hasDerivAt_id t)
          convert h1 using 1
          · funext u
            simp only [Pi.sub_apply, Pi.mul_apply, id_eq]
          · simp only [id_eq, one_mul, mul_inv_cancel₀ htne]
            ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_log.intervalIntegrable,
          Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hεpos.ne']
        ring
      rw [hlog_int]
    have hlow_int := intervalIntegral.integral_mono_on hεle intervalIntegrable_const hint_g
      (fun t ht => (hpoint ε t hεpos hεδ ht.1 ht.2).2.1)
    have hhigh_int := intervalIntegral.integral_mono_on hεle hint_g intervalIntegrable_const
      (fun t ht => (hpoint ε t hεpos hεδ ht.1 ht.2).2.2.1)
    rw [intervalIntegral.integral_const] at hlow_int hhigh_int
    simp only [smul_eq_mul] at hlow_int hhigh_int
    have hlen : (2 * ε - ε) = ε := by ring
    rw [hlen] at hlow_int hhigh_int
    constructor <;> linarith [hInt_eq, hInt_split, hlow_int, hhigh_int]
  have hratio : Filter.Tendsto (fun ε : ℝ => (∫ t in ε..(2 * ε), Real.log ‖L (1 + (t : ℂ) * Complex.I)‖) / (ε * Real.log ε)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (n : ℝ)) := by
    have hlog_tendsto : Filter.Tendsto (fun ε : ℝ => Real.log ε) (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot :=
      Real.tendsto_log_nhdsGT_zero
    have hbound_low : Filter.Tendsto (fun ε : ℝ => (n : ℝ) + (2 * (n : ℝ) * Real.log 2 - (n : ℝ) + Real.log (2 * ‖g 1‖)) / Real.log ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds (n : ℝ)) := by
      have h1 : Filter.Tendsto (fun ε : ℝ => (2 * (n : ℝ) * Real.log 2 - (n : ℝ) + Real.log (2 * ‖g 1‖)) / Real.log ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        Filter.Tendsto.div_atBot tendsto_const_nhds hlog_tendsto
      simpa using tendsto_const_nhds.add h1
    have hbound_high : Filter.Tendsto (fun ε : ℝ => (n : ℝ) + (2 * (n : ℝ) * Real.log 2 - (n : ℝ) + Real.log (‖g 1‖ / 2)) / Real.log ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds (n : ℝ)) := by
      have h1 : Filter.Tendsto (fun ε : ℝ => (2 * (n : ℝ) * Real.log 2 - (n : ℝ) + Real.log (‖g 1‖ / 2)) / Real.log ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        Filter.Tendsto.div_atBot tendsto_const_nhds hlog_tendsto
      simpa using tendsto_const_nhds.add h1
    have hmin_pos : (0 : ℝ) < min (δ / 2) 1 := lt_min (half_pos hδpos) one_pos
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hbound_low hbound_high
    · filter_upwards [(eventually_lt_nhds hmin_pos).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε hεlt hεmem
      have hεpos : 0 < ε := hεmem
      have hεδ : 2 * ε < δ := by
        have h1 : ε < δ / 2 := lt_of_lt_of_le hεlt (min_le_left (δ / 2) 1)
        linarith
      have hεlt1 : ε < 1 := lt_of_lt_of_le hεlt (min_le_right (δ / 2) 1)
      obtain ⟨-, hmean_high⟩ := hmean ε hεpos hεδ
      have hlogε_neg : Real.log ε < 0 := Real.log_neg hεpos hεlt1
      have hden_neg : ε * Real.log ε < 0 := mul_neg_of_pos_of_neg hεpos hlogε_neg
      have hLHS : (n : ℝ) + (2 * (n : ℝ) * Real.log 2 - (n : ℝ) + Real.log (2 * ‖g 1‖)) / Real.log ε =
          ((n : ℝ) * (ε * Real.log ε + 2 * ε * Real.log 2 - ε) + ε * Real.log (2 * ‖g 1‖)) / (ε * Real.log ε) := by
        have hlogε_ne : Real.log ε ≠ 0 := ne_of_lt hlogε_neg
        rw [eq_div_iff (mul_ne_zero hεpos.ne' hlogε_ne)]
        field_simp
        ring
      rw [hLHS, div_le_div_right_of_neg hden_neg]
      exact hmean_high
    · filter_upwards [(eventually_lt_nhds hmin_pos).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε hεlt hεmem
      have hεpos : 0 < ε := hεmem
      have hεδ : 2 * ε < δ := by
        have h1 : ε < δ / 2 := lt_of_lt_of_le hεlt (min_le_left (δ / 2) 1)
        linarith
      have hεlt1 : ε < 1 := lt_of_lt_of_le hεlt (min_le_right (δ / 2) 1)
      obtain ⟨hmean_low, -⟩ := hmean ε hεpos hεδ
      have hlogε_neg : Real.log ε < 0 := Real.log_neg hεpos hεlt1
      have hden_neg : ε * Real.log ε < 0 := mul_neg_of_pos_of_neg hεpos hlogε_neg
      have hRHS : (n : ℝ) + (2 * (n : ℝ) * Real.log 2 - (n : ℝ) + Real.log (‖g 1‖ / 2)) / Real.log ε =
          ((n : ℝ) * (ε * Real.log ε + 2 * ε * Real.log 2 - ε) + ε * Real.log (‖g 1‖ / 2)) / (ε * Real.log ε) := by
        have hlogε_ne : Real.log ε ≠ 0 := ne_of_lt hlogε_neg
        rw [eq_div_iff (mul_ne_zero hεpos.ne' hlogε_ne)]
        field_simp
        ring
      rw [hRHS, div_le_div_right_of_neg hden_neg]
      exact hmean_low
  have hn_rank_real : (n : ℝ) = (Module.finrank ℤ E.toAffine.Point : ℝ) := by
    haveI : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) := nhdsWithin_Ioi_neBot (le_refl (0 : ℝ))
    exact tendsto_nhds_unique hratio hlim
  have hn_rank : n = (Module.finrank ℤ E.toAffine.Point : ℤ) := by
    exact_mod_cast hn_rank_real
  rw [horder2, horder, hn_rank]
  exact WithTop.coe_natCast _
