import Mathlib
theorem circleNevanlinnaProximityBound {L g : ℂ → ℂ} {n : ℕ} (hgana : AnalyticAt ℂ g 1)
    (hg1 : g 1 ≠ 0) (hLg : L =ᶠ[nhds 1] fun z : ℂ => (z - 1) ^ n • g z)
    (hLne : ∀ᶠ w : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L w ≠ 0) :
    ∃ C : ℝ, ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (2 * Real.pi) * ((n : ℝ) * Real.log (1 / ε) - C) ≤
        ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
          (max (Real.log ‖L (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖) 0 +
            max (Real.log (‖L (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖)⁻¹) 0) ∧
      (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
          (max (Real.log ‖L (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖) 0 +
            max (Real.log (‖L (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖)⁻¹) 0)) ≤
        (2 * Real.pi) * ((n : ℝ) * Real.log (1 / ε) + C) := by
  refine ⟨|Real.log ‖g 1‖| + 1, ?_⟩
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
  have hεδ2 : ε < δ2 :=
    lt_of_lt_of_le hεδ' (le_trans (min_le_left (min δ1 δ2) 1) (min_le_right δ1 δ2))
  have hcircle : ∀ θ : ℝ,
      dist (1 + (ε : ℂ) * Complex.exp (θ * Complex.I)) 1 = ε ∧
        (1 + (ε : ℂ) * Complex.exp (θ * Complex.I)) ≠ 1 := by
    intro θ
    have hnorm_exp : ‖Complex.exp (θ * Complex.I)‖ = 1 :=
      Complex.norm_exp_ofReal_mul_I θ
    have hdist : dist (1 + (ε : ℂ) * Complex.exp (θ * Complex.I)) 1 = ε := by
      rw [dist_eq_norm]
      have hsub : 1 + (ε : ℂ) * Complex.exp (θ * Complex.I) - 1 =
          (ε : ℂ) * Complex.exp (θ * Complex.I) := by ring
      rw [hsub, norm_mul, hnorm_exp, mul_one]
      simp [Real.norm_of_nonneg (le_of_lt hε0)]
    refine ⟨hdist, fun heq => ?_⟩
    have hzero : (ε : ℂ) * Complex.exp (θ * Complex.I) = 0 := by
      have hcong := congrArg (fun z : ℂ => z - 1) heq
      simpa using hcong
    rcases mul_eq_zero.mp hzero with hεz | hexpz
    · have hεeq : ε = 0 := by exact_mod_cast hεz
      linarith
    · exact Complex.exp_ne_zero _ hexpz
  have hθpoint : ∀ θ : ℝ,
      (max (Real.log ‖L (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖) 0 +
          max (Real.log (‖L (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖)⁻¹) 0) =
        |(n : ℝ) * Real.log ε +
          Real.log ‖g (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖| ∧
        (n : ℝ) * Real.log (1 / ε) - (|Real.log ‖g 1‖| + 1) ≤
          |(n : ℝ) * Real.log ε +
            Real.log ‖g (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖| ∧
        |(n : ℝ) * Real.log ε +
            Real.log ‖g (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖| ≤
          (n : ℝ) * Real.log (1 / ε) + (|Real.log ‖g 1‖| + 1) ∧
        AnalyticAt ℂ g (1 + (ε : ℂ) * Complex.exp (θ * Complex.I)) ∧
        g (1 + (ε : ℂ) * Complex.exp (θ * Complex.I)) ≠ 0 := by
    intro θ
    obtain ⟨hdist, hwne⟩ := hcircle θ
    obtain ⟨⟨hgw_ana, hgw_ne⟩, hlogw, hLeq⟩ :=
      hδ1 (y := 1 + (ε : ℂ) * Complex.exp (θ * Complex.I)) (by rw [hdist]; exact hεδ1)
    have hLw : L (1 + (ε : ℂ) * Complex.exp (θ * Complex.I)) =
        ((1 + (ε : ℂ) * Complex.exp (θ * Complex.I)) - 1) ^ n *
          g (1 + (ε : ℂ) * Complex.exp (θ * Complex.I)) := by
      have heq := hLeq.eq_of_nhds
      simpa [smul_eq_mul] using heq
    have hnormw : ‖(1 + (ε : ℂ) * Complex.exp (θ * Complex.I)) - 1‖ = ε := by
      rw [← dist_eq_norm]
      exact hdist
    have hlogL : Real.log ‖L (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖ =
        (n : ℝ) * Real.log ε +
          Real.log ‖g (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖ := by
      rw [hLw, norm_mul, norm_pow, hnormw,
        Real.log_mul (pow_ne_zero n (ne_of_gt hε0)) (norm_ne_zero_iff.mpr hgw_ne),
        Real.log_pow]
    have hid : (max (Real.log ‖L (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖) 0 +
          max (Real.log (‖L (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖)⁻¹) 0) =
        |(n : ℝ) * Real.log ε +
          Real.log ‖g (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖| := by
      rw [hlogL, Real.log_inv, hlogL]
      rcases le_total ((n : ℝ) * Real.log ε +
          Real.log ‖g (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖) 0 with ha | ha
      · rw [max_eq_right ha, max_eq_left (by linarith), abs_of_nonpos ha]
        simp
      · rw [max_eq_left ha, max_eq_right (by linarith), abs_of_nonneg ha]
        simp
    have hlogε : Real.log (1 / ε) = -Real.log ε := by
      rw [one_div, Real.log_inv]
    have hXnn : 0 ≤ (n : ℝ) * Real.log (1 / ε) := by
      apply mul_nonneg (Nat.cast_nonneg n)
      apply Real.log_nonneg
      rw [le_div_iff₀ hε0]
      simpa using le_of_lt hε1
    have heqexpr : (n : ℝ) * Real.log ε +
          Real.log ‖g (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖ =
        Real.log ‖g (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖ -
          (n : ℝ) * Real.log (1 / ε) := by
      rw [hlogε]
      ring
    have hlo : (n : ℝ) * Real.log (1 / ε) - (|Real.log ‖g 1‖| + 1) ≤
        |(n : ℝ) * Real.log ε +
          Real.log ‖g (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖| := by
      rw [heqexpr]
      have htri := abs_abs_sub_abs_le_abs_sub ((n : ℝ) * Real.log (1 / ε))
        (Real.log ‖g (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖)
      rw [abs_sub_comm ((n : ℝ) * Real.log (1 / ε))
        (Real.log ‖g (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖)] at htri
      have hle : |(n : ℝ) * Real.log (1 / ε)| -
            |Real.log ‖g (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖| ≤
          |Real.log ‖g (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖ -
            (n : ℝ) * Real.log (1 / ε)| :=
        le_trans (le_abs_self _) htri
      rw [abs_of_nonneg hXnn] at hle
      linarith [hle, hlogw]
    have hhi : |(n : ℝ) * Real.log ε +
          Real.log ‖g (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖| ≤
        (n : ℝ) * Real.log (1 / ε) + (|Real.log ‖g 1‖| + 1) := by
      rw [heqexpr]
      have htri : |Real.log ‖g (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖ -
            (n : ℝ) * Real.log (1 / ε)| ≤
          |Real.log ‖g (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖| +
            |(n : ℝ) * Real.log (1 / ε)| :=
        abs_sub _ _
      rw [abs_of_nonneg hXnn] at htri
      linarith [htri, hlogw]
    exact ⟨hid, hlo, hhi, hgw_ana, hgw_ne⟩
  have hcont_rhs : Continuous fun θ : ℝ =>
      |(n : ℝ) * Real.log ε +
        Real.log ‖g (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖| := by
    rw [continuous_iff_continuousAt]
    intro θ
    have hw_cont : ContinuousAt
        (fun θ : ℝ => 1 + (ε : ℂ) * Complex.exp (θ * Complex.I)) θ := by
      fun_prop
    apply ContinuousAt.abs
    apply ContinuousAt.add continuousAt_const
    exact ((hθpoint θ).2.2.2.1.continuousAt.comp_of_eq hw_cont rfl).norm.log
      (norm_ne_zero_iff.mpr (hθpoint θ).2.2.2.2)
  have hint_eq : (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
        (max (Real.log ‖L (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖) 0 +
          max (Real.log (‖L (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖)⁻¹) 0)) =
      ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
        |(n : ℝ) * Real.log ε +
          Real.log ‖g (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖| := by
    apply intervalIntegral.integral_congr
    intro θ _
    exact (hθpoint θ).1
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hint_int : IntervalIntegrable (fun θ : ℝ =>
      |(n : ℝ) * Real.log ε +
        Real.log ‖g (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖|)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    hcont_rhs.intervalIntegrable 0 (2 * Real.pi)
  constructor
  · rw [hint_eq]
    have hle := intervalIntegral.integral_mono_on hpi
      intervalIntegrable_const hint_int
      (fun θ _ => (hθpoint θ).2.1)
    have hconst : (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
        ((n : ℝ) * Real.log (1 / ε) - (|Real.log ‖g 1‖| + 1))) =
        (2 * Real.pi) * ((n : ℝ) * Real.log (1 / ε) - (|Real.log ‖g 1‖| + 1)) := by
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [hconst] at hle
    exact hle
  · rw [hint_eq]
    have hle := intervalIntegral.integral_mono_on hpi
      hint_int intervalIntegrable_const
      (fun θ _ => (hθpoint θ).2.2.1)
    have hconst : (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
        ((n : ℝ) * Real.log (1 / ε) + (|Real.log ‖g 1‖| + 1))) =
        (2 * Real.pi) * ((n : ℝ) * Real.log (1 / ε) + (|Real.log ‖g 1‖| + 1)) := by
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [hconst] at hle
    exact hle
theorem Conjectures.CenterManuscripts.RankWeakFromConnectedCircleNevanlinnaProximity : ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ w : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L w ≠ 0) ∧ AnalyticAt ℂ L 1 ∧ (∀ k : ℤ, (k < (Module.finrank ℤ E.toAffine.Point : ℤ) → ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ((k : ℝ) + 1 / 2) * (2 * Real.pi) * Real.log (1 / ε) ≤ ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), (max (Real.log ‖L (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖) 0 + max (Real.log (‖L (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖)⁻¹) 0)) ∧ ((Module.finrank ℤ E.toAffine.Point : ℤ) < k → ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), (max (Real.log ‖L (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖) 0 + max (Real.log (‖L (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖)⁻¹) 0)) ≤ ((k : ℝ) - 1 / 2) * (2 * Real.pi) * Real.log (1 / ε))) ∧ ∃ L' : ℂ → ℂ, Meromorphic L' ∧ ∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) → ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point) := by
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
  obtain ⟨C, hV⟩ := circleNevanlinnaProximityBound hgana hg1 hLg hLne
  have hloglarge : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      2 * C + 2 < Real.log (1 / ε) := by
    refine Metric.mem_nhdsWithin_iff.mpr
      ⟨Real.exp (-(2 * C + 2)), Real.exp_pos _, fun ε hεmem => ?_⟩
    obtain ⟨hεδ, hεpos⟩ := hεmem
    have hε0 : 0 < ε := hεpos
    have hεlt : ε < Real.exp (-(2 * C + 2)) := by
      have hεδist : dist ε 0 < Real.exp (-(2 * C + 2)) := hεδ
      rw [dist_zero_right, Real.norm_of_nonneg (le_of_lt hε0)] at hεδist
      exact hεδist
    have hloglt : Real.log ε < -(2 * C + 2) := by
      have hlt := Real.log_lt_log hε0 hεlt
      rwa [Real.log_exp] at hlt
    have hlogeq : Real.log (1 / ε) = -Real.log ε := by
      rw [one_div, Real.log_inv]
    show 2 * C + 2 < Real.log (1 / ε)
    rw [hlogeq]
    linarith
  have hnr : n = Module.finrank ℤ E.toAffine.Point := by
    rcases lt_trichotomy n (Module.finrank ℤ E.toAffine.Point) with hlt | heq | hgt
    · exfalso
      have hk : (n : ℤ) < (Module.finrank ℤ E.toAffine.Point : ℤ) := by
        exact_mod_cast hlt
      obtain ⟨ε, hε1, hε2, hε3⟩ :=
        (((hprox (n : ℤ)).1 hk).and (hV.and hloglarge)).exists
      have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
      have hprod : 0 < Real.pi * (Real.log (1 / ε) - 2 * C) :=
        mul_pos hpi (by linarith)
      push_cast at hε1
      nlinarith [hε1, hε2.2, hprod, hpi]
    · exact heq
    · exfalso
      have hk : (Module.finrank ℤ E.toAffine.Point : ℤ) < (n : ℤ) := by
        exact_mod_cast hgt
      obtain ⟨ε, hε1, hε2, hε3⟩ :=
        (((hprox (n : ℤ)).2 hk).and (hV.and hloglarge)).exists
      have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
      have hprod : 0 < Real.pi * (Real.log (1 / ε) - 2 * C) :=
        mul_pos hpi (by linarith)
      push_cast at hε1
      nlinarith [hε1, hε2.1, hprod, hpi]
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
