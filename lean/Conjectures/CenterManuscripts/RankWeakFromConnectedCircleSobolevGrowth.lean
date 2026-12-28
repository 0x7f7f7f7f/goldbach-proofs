import Mathlib

theorem Conjectures.CenterManuscripts.RankWeakFromConnectedCircleSobolevGrowth : (((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ s in nhdsWithin (1 : ℂ) {1}ᶜ, L s ≠ 0) ∧ Filter.Tendsto (fun ε : ℝ => Real.log ((∫ θ in (0 : ℝ)..(2 * Real.pi), ‖L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ + ε * ‖deriv L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) / (2 * Real.pi)) / Real.log ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Module.finrank ℤ E.toAffine.Point : ℝ))) ∧ (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s)))) → ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point)) := by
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
  have hgood : ∀ᶠ w in nhds (1 : ℂ), w ∈ V ∧ AnalyticAt ℂ g w ∧ ‖g 1‖ / 2 < ‖g w‖ ∧ ‖g w‖ < 2 * ‖g 1‖ ∧ ‖deriv g w‖ < ‖deriv g 1‖ + 1 := by
    have hgt : ∀ᶠ w in nhds (1 : ℂ), ‖g 1‖ / 2 < ‖g w‖ :=
      (hg_an.continuousAt.norm).eventually (eventually_gt_nhds (half_lt_self hc))
    have hlt : ∀ᶠ w in nhds (1 : ℂ), ‖g w‖ < 2 * ‖g 1‖ :=
      (hg_an.continuousAt.norm).eventually (eventually_lt_nhds (by linarith [hc] : ‖g 1‖ < 2 * ‖g 1‖))
    have hlt2 : ∀ᶠ w in nhds (1 : ℂ), ‖deriv g w‖ < ‖deriv g 1‖ + 1 :=
      (hg_an.deriv.continuousAt.norm).eventually (eventually_lt_nhds (by linarith [norm_nonneg (deriv g 1)] : ‖deriv g 1‖ < ‖deriv g 1‖ + 1))
    filter_upwards [hVopen.mem_nhds h1V, hg_an.eventually_analyticAt, hgt, hlt, hlt2] with w hw1 hw2 hw3 hw4 hw5
    exact ⟨hw1, hw2, hw3, hw4, hw5⟩
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hgood
  set Cbig : ℝ := 2 * ‖g 1‖ + (|(n : ℝ)| * (2 * ‖g 1‖) + (‖deriv g 1‖ + 1)) with hCbig
  have hCbig_pos : 0 < Cbig := by
    rw [hCbig]
    have h1 : 0 ≤ |(n : ℝ)| * (2 * ‖g 1‖) := mul_nonneg (abs_nonneg _) (by linarith [hc])
    linarith [hc, norm_nonneg (deriv g 1), h1]
  have hderiv_formula : ∀ w : ℂ, w ∈ V → w ≠ 1 → AnalyticAt ℂ g w →
      deriv L w = (n : ℂ) * (w - 1) ^ (n - 1) * g w + (w - 1) ^ n * deriv g w := by
    intro w hwV hw_ne hw_an
    have hev_w : L =ᶠ[nhds w] fun u => (u - 1) ^ n * g u := by
      refine mem_nhds_iff.mpr ⟨V ∩ {1}ᶜ, ?_, hVopen.inter isClosed_singleton.isOpen_compl, ⟨hwV, by simpa using hw_ne⟩⟩
      intro u hu
      have hmem := hVsub hu
      simp only [Set.mem_setOf_eq, smul_eq_mul] at hmem
      exact hmem
    have hd1 : DifferentiableAt ℂ (fun u : ℂ => (u - 1) ^ n) w :=
      (differentiableAt_id.sub_const 1).zpow (Or.inl (sub_ne_zero.mpr hw_ne))
    have hderiv_pow : deriv (fun u : ℂ => (u - 1) ^ n) w = (n : ℂ) * (w - 1) ^ (n - 1) := by
      have h2 := (hasDerivAt_zpow n (w - 1) (Or.inl (sub_ne_zero.mpr hw_ne))).comp w ((hasDerivAt_id w).sub_const 1)
      have h3 : HasDerivAt (fun u : ℂ => (u - 1) ^ n) ((n : ℂ) * (w - 1) ^ (n - 1)) w := by
        simpa only [Function.comp_def, id_eq, mul_one] using h2
      exact h3.deriv
    rw [Filter.EventuallyEq.deriv_eq hev_w, deriv_fun_mul hd1 hw_an.differentiableAt, hderiv_pow]
  have hpoint : ∀ (ε : ℝ) (w : ℂ), 0 < ε → ε < δ → ε ≤ 1 → ‖w - 1‖ = ε →
      ε ^ n * (‖g 1‖ / 2) ≤ ‖L w‖ + ε * ‖deriv L w‖ ∧
      ‖L w‖ + ε * ‖deriv L w‖ ≤ ε ^ n * Cbig ∧
      ContinuousAt (deriv L) w ∧ DifferentiableAt ℂ L w := by
    intro ε w hεpos hεδ hε1 hwnorm
    have hw_ne : w ≠ 1 := by
      intro hw
      rw [hw] at hwnorm
      simp at hwnorm
      linarith
    have hdist : dist w 1 < δ := by
      rw [dist_eq_norm, hwnorm]
      exact hεδ
    obtain ⟨hwV, hw_an, hg_low, hg_high, hderiv_g⟩ := hδ hdist
    have hw_eq : L w = (w - 1) ^ n * g w := by
      have hmem := hVsub ⟨hwV, by simpa using hw_ne⟩
      simp only [Set.mem_setOf_eq, smul_eq_mul] at hmem
      exact hmem
    have hLnorm : ‖L w‖ = ε ^ n * ‖g w‖ := by
      rw [hw_eq, norm_mul, norm_zpow, hwnorm]
    have hεn_pos : 0 < ε ^ n := zpow_pos hεpos n
    have hεpow : ε * ε ^ (n - 1) = ε ^ n := by
      have h1 : ε ^ n = ε * ε ^ (n - 1) := by
        conv_lhs => rw [show n = 1 + (n - 1) by omega, zpow_add₀ hεpos.ne', zpow_one]
      exact h1.symm
    have hderiv_bound : ε * ‖deriv L w‖ ≤ ε ^ n * (|(n : ℝ)| * (2 * ‖g 1‖) + (‖deriv g 1‖ + 1)) := by
      have htri : ‖deriv L w‖ ≤ ‖(n : ℂ) * (w - 1) ^ (n - 1) * g w‖ + ‖(w - 1) ^ n * deriv g w‖ := by
        rw [hderiv_formula w hwV hw_ne hw_an]
        have htri2 := dist_triangle ((n : ℂ) * (w - 1) ^ (n - 1) * g w + (w - 1) ^ n * deriv g w) ((n : ℂ) * (w - 1) ^ (n - 1) * g w) 0
        rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at htri2
        simp only [sub_zero] at htri2
        have hsub : (n : ℂ) * (w - 1) ^ (n - 1) * g w + (w - 1) ^ n * deriv g w - (n : ℂ) * (w - 1) ^ (n - 1) * g w = (w - 1) ^ n * deriv g w := by ring
        rw [hsub] at htri2
        linarith [htri2]
      have hterm1 : ‖(n : ℂ) * (w - 1) ^ (n - 1) * g w‖ ≤ |(n : ℝ)| * ε ^ (n - 1) * (2 * ‖g 1‖) := by
        have hnormn : ‖(n : ℂ)‖ = |(n : ℝ)| := by simp
        rw [norm_mul, norm_mul, norm_zpow, hwnorm, hnormn]
        exact mul_le_mul_of_nonneg_left hg_high.le (mul_nonneg (abs_nonneg _) (zpow_pos hεpos _).le)
      have hterm2 : ‖(w - 1) ^ n * deriv g w‖ ≤ ε ^ n * (‖deriv g 1‖ + 1) := by
        rw [norm_mul, norm_zpow, hwnorm]
        exact mul_le_mul_of_nonneg_left hderiv_g.le hεn_pos.le
      calc ε * ‖deriv L w‖ ≤ ε * (|(n : ℝ)| * ε ^ (n - 1) * (2 * ‖g 1‖) + ε ^ n * (‖deriv g 1‖ + 1)) :=
            mul_le_mul_of_nonneg_left (le_trans htri (by linarith [hterm1, hterm2])) hεpos.le
        _ = ε ^ n * (|(n : ℝ)| * (2 * ‖g 1‖)) + ε * (ε ^ n * (‖deriv g 1‖ + 1)) := by
            rw [mul_add]
            congr 1
            calc ε * (|(n : ℝ)| * ε ^ (n - 1) * (2 * ‖g 1‖)) = (ε * ε ^ (n - 1)) * (|(n : ℝ)| * (2 * ‖g 1‖)) := by ring
              _ = ε ^ n * (|(n : ℝ)| * (2 * ‖g 1‖)) := by rw [hεpow]
        _ ≤ ε ^ n * (|(n : ℝ)| * (2 * ‖g 1‖)) + ε ^ n * (‖deriv g 1‖ + 1) := by
            have hD : 0 ≤ ε ^ n * (‖deriv g 1‖ + 1) :=
              mul_nonneg hεn_pos.le (by linarith [norm_nonneg (deriv g 1)])
            nlinarith [mul_nonneg (sub_nonneg.mpr hε1) hD]
        _ = ε ^ n * (|(n : ℝ)| * (2 * ‖g 1‖) + (‖deriv g 1‖ + 1)) := by ring
    have hderivL_cont : ContinuousAt (deriv L) w := by
      have hev_deriv : deriv L =ᶠ[nhds w] fun u => (n : ℂ) * (u - 1) ^ (n - 1) * g u + (u - 1) ^ n * deriv g u := by
        filter_upwards [((hVopen.inter isClosed_singleton.isOpen_compl).inter Metric.isOpen_ball).mem_nhds ⟨⟨hwV, by simpa using hw_ne⟩, hdist⟩] with u hu
        obtain ⟨⟨huV, hu_ne_mem⟩, hu_ball⟩ := hu
        have hu_ne : u ≠ 1 := by simpa using hu_ne_mem
        have hu_an : AnalyticAt ℂ g u := (hδ hu_ball).2.1
        exact hderiv_formula u huV hu_ne hu_an
      have hRHS_cont : ContinuousAt (fun u => (n : ℂ) * (u - 1) ^ (n - 1) * g u + (u - 1) ^ n * deriv g u) w := by
        apply ContinuousAt.add
        · apply ContinuousAt.mul
          · apply ContinuousAt.mul continuousAt_const
            exact (continuousAt_id.sub continuousAt_const).zpow₀ (n - 1) (Or.inl (sub_ne_zero.mpr hw_ne))
          · exact hw_an.continuousAt
        · apply ContinuousAt.mul
          · exact (continuousAt_id.sub continuousAt_const).zpow₀ n (Or.inl (sub_ne_zero.mpr hw_ne))
          · exact hw_an.deriv.continuousAt
      exact hRHS_cont.congr hev_deriv.symm
    have hL_diff : DifferentiableAt ℂ L w := by
      have hev_w : L =ᶠ[nhds w] fun u => (u - 1) ^ n * g u := by
        refine mem_nhds_iff.mpr ⟨V ∩ {1}ᶜ, ?_, hVopen.inter isClosed_singleton.isOpen_compl, ⟨hwV, by simpa using hw_ne⟩⟩
        intro u hu
        have hmem := hVsub hu
        simp only [Set.mem_setOf_eq, smul_eq_mul] at hmem
        exact hmem
      apply DifferentiableAt.congr_of_eventuallyEq _ hev_w
      have hd1 : DifferentiableAt ℂ (fun u : ℂ => (u - 1) ^ n) w :=
        (differentiableAt_id.sub_const 1).zpow (Or.inl (sub_ne_zero.mpr hw_ne))
      exact hd1.mul hw_an.differentiableAt
    refine ⟨?_, ?_, hderivL_cont, hL_diff⟩
    · have h1 : ε ^ n * (‖g 1‖ / 2) ≤ ‖L w‖ := by
        rw [hLnorm]
        exact mul_le_mul_of_nonneg_left hg_low.le hεn_pos.le
      have h2 : 0 ≤ ε * ‖deriv L w‖ := mul_nonneg hεpos.le (norm_nonneg _)
      linarith
    · have h1 : ‖L w‖ ≤ ε ^ n * (2 * ‖g 1‖) := by
        rw [hLnorm]
        exact mul_le_mul_of_nonneg_left hg_high.le hεn_pos.le
      have hC : ε ^ n * Cbig = ε ^ n * (2 * ‖g 1‖) + ε ^ n * (|(n : ℝ)| * (2 * ‖g 1‖) + (‖deriv g 1‖ + 1)) := by
        rw [hCbig]
        ring
      linarith
  have hmean : ∀ ε : ℝ, 0 < ε → ε < δ → ε ≤ 1 →
      ε ^ n * (‖g 1‖ / 2) ≤ (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ + ε * ‖deriv L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) / (2 * Real.pi) ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ + ε * ‖deriv L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) / (2 * Real.pi) ≤ ε ^ n * Cbig := by
    intro ε hεpos hεδ hε1
    have hnorm_pt : ∀ θ : ℝ, ‖(1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - 1‖ = ε := by
      intro θ
      have h1 : (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - 1 = (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by ring
      rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hεpos]
    have hcont : Continuous (fun θ : ℝ => ‖L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ + ε * ‖deriv L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) := by
      rw [continuous_iff_continuousAt]
      intro θ
      obtain ⟨-, -, hderiv_cont, hL_diff⟩ := hpoint ε _ hεpos hεδ hε1 (hnorm_pt θ)
      have hz_cont : ContinuousAt (fun θ' : ℝ => 1 + (ε : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I)) θ := by fun_prop
      apply ContinuousAt.add
      · exact ContinuousAt.comp (f := fun θ' : ℝ => 1 + (ε : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I)) (g := fun w : ℂ => ‖L w‖) hL_diff.continuousAt.norm hz_cont
      · apply ContinuousAt.mul continuousAt_const
        exact ContinuousAt.comp (f := fun θ' : ℝ => 1 + (ε : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I)) (g := fun w : ℂ => ‖deriv L w‖) hderiv_cont.norm hz_cont
    have hint : IntervalIntegrable (fun θ : ℝ => ‖L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ + ε * ‖deriv L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) MeasureTheory.volume 0 (2 * Real.pi) :=
      hcont.intervalIntegrable 0 (2 * Real.pi)
    have hlow_int := intervalIntegral.integral_mono_on Real.two_pi_pos.le intervalIntegrable_const hint (fun θ _ => (hpoint ε _ hεpos hεδ hε1 (hnorm_pt θ)).1)
    have hhigh_int := intervalIntegral.integral_mono_on Real.two_pi_pos.le hint intervalIntegrable_const (fun θ _ => (hpoint ε _ hεpos hεδ hε1 (hnorm_pt θ)).2.1)
    rw [intervalIntegral.integral_const] at hlow_int hhigh_int
    simp only [sub_zero, smul_eq_mul] at hlow_int hhigh_int
    constructor
    · rw [le_div_iff₀ Real.two_pi_pos]
      linarith [hlow_int]
    · rw [div_le_iff₀ Real.two_pi_pos]
      linarith [hhigh_int]
  have hratio : Filter.Tendsto (fun ε : ℝ => Real.log ((∫ θ in (0 : ℝ)..(2 * Real.pi), ‖L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ + ε * ‖deriv L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) / (2 * Real.pi)) / Real.log ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds (n : ℝ)) := by
    have hlog_tendsto : Filter.Tendsto (fun ε : ℝ => Real.log ε) (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot :=
      Real.tendsto_log_nhdsGT_zero
    have hbound_low : Filter.Tendsto (fun ε : ℝ => (n : ℝ) + Real.log Cbig / Real.log ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds (n : ℝ)) := by
      have h1 : Filter.Tendsto (fun ε : ℝ => Real.log Cbig / Real.log ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        Filter.Tendsto.div_atBot tendsto_const_nhds hlog_tendsto
      simpa using tendsto_const_nhds.add h1
    have hbound_high : Filter.Tendsto (fun ε : ℝ => (n : ℝ) + Real.log (‖g 1‖ / 2) / Real.log ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds (n : ℝ)) := by
      have h1 : Filter.Tendsto (fun ε : ℝ => Real.log (‖g 1‖ / 2) / Real.log ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        Filter.Tendsto.div_atBot tendsto_const_nhds hlog_tendsto
      simpa using tendsto_const_nhds.add h1
    have hmin_pos : (0 : ℝ) < min δ 1 := lt_min hδpos one_pos
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hbound_low hbound_high
    · filter_upwards [(eventually_lt_nhds hmin_pos).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε hεlt hεmem
      have hεpos : 0 < ε := hεmem
      have hεδ : ε < δ := lt_of_lt_of_le hεlt (min_le_left δ 1)
      have hε1 : ε ≤ 1 := le_of_lt (lt_of_lt_of_le hεlt (min_le_right δ 1))
      have hεlt1 : ε < 1 := lt_of_lt_of_le hεlt (min_le_right δ 1)
      obtain ⟨hmean_low, hmean_high⟩ := hmean ε hεpos hεδ hε1
      set M : ℝ := (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ + ε * ‖deriv L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) / (2 * Real.pi) with hM_def
      have hM_pos : 0 < M := lt_of_lt_of_le (mul_pos (zpow_pos hεpos n) (half_pos hc)) hmean_low
      have hlog_high : Real.log M ≤ (n : ℝ) * Real.log ε + Real.log Cbig := by
        have h := Real.log_le_log hM_pos hmean_high
        rwa [Real.log_mul (zpow_pos hεpos n).ne' hCbig_pos.ne', Real.log_zpow] at h
      have hlogε_neg : Real.log ε < 0 := Real.log_neg hεpos hεlt1
      have hlogε_ne : Real.log ε ≠ 0 := ne_of_lt hlogε_neg
      have hLHS : (n : ℝ) + Real.log Cbig / Real.log ε = ((n : ℝ) * Real.log ε + Real.log Cbig) / Real.log ε := by
        field_simp
      rw [hLHS, div_le_div_right_of_neg hlogε_neg]
      exact hlog_high
    · filter_upwards [(eventually_lt_nhds hmin_pos).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε hεlt hεmem
      have hεpos : 0 < ε := hεmem
      have hεδ : ε < δ := lt_of_lt_of_le hεlt (min_le_left δ 1)
      have hε1 : ε ≤ 1 := le_of_lt (lt_of_lt_of_le hεlt (min_le_right δ 1))
      have hεlt1 : ε < 1 := lt_of_lt_of_le hεlt (min_le_right δ 1)
      obtain ⟨hmean_low, hmean_high⟩ := hmean ε hεpos hεδ hε1
      set M : ℝ := (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ + ε * ‖deriv L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) / (2 * Real.pi) with hM_def
      have hlow_pos : 0 < ε ^ n * (‖g 1‖ / 2) := mul_pos (zpow_pos hεpos n) (half_pos hc)
      have hlog_low : (n : ℝ) * Real.log ε + Real.log (‖g 1‖ / 2) ≤ Real.log M := by
        have h := Real.log_le_log hlow_pos hmean_low
        rwa [Real.log_mul (zpow_pos hεpos n).ne' (half_pos hc).ne', Real.log_zpow] at h
      have hlogε_neg : Real.log ε < 0 := Real.log_neg hεpos hεlt1
      have hlogε_ne : Real.log ε ≠ 0 := ne_of_lt hlogε_neg
      have hRHS : (n : ℝ) + Real.log (‖g 1‖ / 2) / Real.log ε = ((n : ℝ) * Real.log ε + Real.log (‖g 1‖ / 2)) / Real.log ε := by
        field_simp
      rw [hRHS, div_le_div_right_of_neg hlogε_neg]
      exact hlog_low
  have hn_rank_real : (n : ℝ) = (Module.finrank ℤ E.toAffine.Point : ℝ) := by
    haveI : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) := nhdsWithin_Ioi_neBot (le_refl (0 : ℝ))
    exact tendsto_nhds_unique hratio hlim
  have hn_rank : n = (Module.finrank ℤ E.toAffine.Point : ℤ) := by
    exact_mod_cast hn_rank_real
  rw [horder2, horder, hn_rank]
  exact WithTop.coe_natCast _
