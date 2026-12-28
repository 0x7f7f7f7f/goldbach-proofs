import Mathlib

theorem Conjectures.CenterManuscripts.RankWeakFromConnectedCircleMinimumModulus : (((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ s in nhdsWithin (1 : ℂ) {1}ᶜ, L s ≠ 0) ∧ (∀ k : ℤ, ∀ M : ℝ, 0 < M → (k < (Module.finrank ℤ E.toAffine.Point : ℤ) → ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), (⨅ w ∈ Metric.sphere (1 : ℂ) ε, ENNReal.ofReal ‖L w‖) ≤ ENNReal.ofReal (M * ε ^ k)) ∧ ((Module.finrank ℤ E.toAffine.Point : ℤ) < k → ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ENNReal.ofReal (M * ε ^ k) ≤ (⨅ w ∈ Metric.sphere (1 : ℂ) ε, ENNReal.ofReal ‖L w‖)))) ∧ (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s)))) → ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point)) := by
  intro h
  obtain ⟨hsrc, hglob⟩ := h
  intro E hE
  obtain ⟨L, U, hUopen, hUconn, h1U, ⟨s0, hs0U, hs0re⟩, hLmer, hLagree, hLne, hMin⟩ := hsrc E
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
  have hgood : ∀ᶠ w in nhds (1 : ℂ), w ∈ V ∧ ‖g 1‖ / 2 < ‖g w‖ ∧ ‖g w‖ < 2 * ‖g 1‖ := by
    have hgt : ∀ᶠ w in nhds (1 : ℂ), ‖g 1‖ / 2 < ‖g w‖ :=
      (hg_an.continuousAt.norm).eventually (eventually_gt_nhds (half_lt_self hc))
    have hlt : ∀ᶠ w in nhds (1 : ℂ), ‖g w‖ < 2 * ‖g 1‖ :=
      (hg_an.continuousAt.norm).eventually (eventually_lt_nhds (by linarith [hc] : ‖g 1‖ < 2 * ‖g 1‖))
    filter_upwards [hVopen.mem_nhds h1V, hgt, hlt] with w hw1 hw2 hw3
    exact ⟨hw1, hw2, hw3⟩
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hgood
  have hbound : ∀ w : ℂ, dist w 1 < δ → w ≠ 1 →
      (‖g 1‖ / 2) * (dist w 1) ^ n < ‖L w‖ ∧ ‖L w‖ < (2 * ‖g 1‖) * (dist w 1) ^ n := by
    intro w hwδ hwne
    obtain ⟨hwV, hg_low, hg_high⟩ := hδ hwδ
    have hw_eq : L w = (w - 1) ^ n * g w := by
      have hmem := hVsub ⟨hwV, by simpa using hwne⟩
      simp only [Set.mem_setOf_eq, smul_eq_mul] at hmem
      exact hmem
    have hLnorm : ‖L w‖ = (dist w 1) ^ n * ‖g w‖ := by
      rw [hw_eq, norm_mul, norm_zpow, dist_eq_norm]
    have hpow_pos : 0 < (dist w 1) ^ n := zpow_pos (dist_pos.mpr hwne) n
    constructor
    · rw [hLnorm, mul_comm (‖g 1‖ / 2) ((dist w 1) ^ n)]
      exact mul_lt_mul_of_pos_left hg_low hpow_pos
    · rw [hLnorm, mul_comm (2 * ‖g 1‖) ((dist w 1) ^ n)]
      exact mul_lt_mul_of_pos_left hg_high hpow_pos
  have hdist : ∀ t : ℝ, dist (1 + (t : ℂ)) 1 = |t| := by
    intro t
    have h1 : (1 + (t : ℂ)) - 1 = (t : ℂ) := by ring
    rw [dist_eq_norm, h1, Complex.norm_real, Real.norm_eq_abs]
  have hδev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε < δ :=
    (eventually_lt_nhds hδpos).filter_mono nhdsWithin_le_nhds
  have hA : ∀ ε : ℝ, 0 < ε → ε < δ →
      ENNReal.ofReal ((‖g 1‖ / 2) * ε ^ n) ≤
      ⨅ w ∈ Metric.sphere (1 : ℂ) ε, ENNReal.ofReal ‖L w‖ := by
    intro ε hεpos hεδ
    apply le_iInf
    intro w
    apply le_iInf
    intro hw
    have hdistw : dist w 1 = ε := Metric.mem_sphere.mp hw
    have hwne : w ≠ 1 := by
      intro hw1
      rw [hw1, dist_self] at hdistw
      linarith
    have hb := (hbound w (by rw [hdistw]; exact hεδ) hwne).1
    rw [hdistw] at hb
    exact ENNReal.ofReal_le_ofReal hb.le
  have hB : ∀ ε : ℝ, 0 < ε → ε < δ →
      (⨅ w ∈ Metric.sphere (1 : ℂ) ε, ENNReal.ofReal ‖L w‖) ≤
      ENNReal.ofReal ((2 * ‖g 1‖) * ε ^ n) := by
    intro ε hεpos hεδ
    have hmem : (1 + (ε : ℂ)) ∈ Metric.sphere (1 : ℂ) ε := by
      rw [Metric.mem_sphere, hdist ε, abs_of_pos hεpos]
    have hwne : (1 + (ε : ℂ)) ≠ 1 := by
      intro hw
      have h2 : (ε : ℂ) = 0 := by
        have h3 := congrArg (fun z : ℂ => z - 1) hw
        simpa using h3
      have h4 : ε = 0 := by exact_mod_cast h2
      linarith
    have hb := (hbound (1 + (ε : ℂ))
      (by rw [hdist ε, abs_of_pos hεpos]; exact hεδ) hwne).2
    rw [hdist ε, abs_of_pos hεpos] at hb
    calc (⨅ w ∈ Metric.sphere (1 : ℂ) ε, ENNReal.ofReal ‖L w‖)
        ≤ ENNReal.ofReal ‖L (1 + (ε : ℂ))‖ :=
          le_trans (iInf_le _ (1 + (ε : ℂ))) (iInf_le _ hmem)
      _ ≤ ENNReal.ofReal ((2 * ‖g 1‖) * ε ^ n) :=
          ENNReal.ofReal_le_ofReal hb.le
  rcases lt_trichotomy n (Module.finrank ℤ E.toAffine.Point : ℤ) with hlt | heq | hgt
  · have hMpos : 0 < ‖g 1‖ / 4 := by linarith [hc]
    have hev := (hMin n _ hMpos).1 hlt
    have hfalse : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), False := by
      filter_upwards [self_mem_nhdsWithin, hδev, hev] with ε hεpos hεδ hle
      have hεpos' : 0 < ε := hεpos
      have hYpos : 0 < ε ^ n := zpow_pos hεpos' n
      have hltE : ENNReal.ofReal ((‖g 1‖ / 4) * ε ^ n) <
          ENNReal.ofReal ((‖g 1‖ / 2) * ε ^ n) := by
        rw [ENNReal.ofReal_lt_ofReal_iff
          (mul_pos (by linarith [hc]) hYpos)]
        exact mul_lt_mul_of_pos_right (by linarith [hc]) hYpos
      exact (not_le.mpr hltE) (le_trans (hA ε hεpos' hεδ) hle)
    obtain ⟨ε, hε⟩ := hfalse.exists
    exact hε.elim
  · rw [horder2, horder, heq]
    exact WithTop.coe_natCast _
  · have hMpos : 0 < 4 * ‖g 1‖ := by linarith [hc]
    have hev := (hMin n _ hMpos).2 hgt
    have hfalse : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), False := by
      filter_upwards [self_mem_nhdsWithin, hδev, hev] with ε hεpos hεδ hle
      have hεpos' : 0 < ε := hεpos
      have hYpos : 0 < ε ^ n := zpow_pos hεpos' n
      have hltE : ENNReal.ofReal ((2 * ‖g 1‖) * ε ^ n) <
          ENNReal.ofReal ((4 * ‖g 1‖) * ε ^ n) := by
        rw [ENNReal.ofReal_lt_ofReal_iff
          (mul_pos (by linarith [hc]) hYpos)]
        exact mul_lt_mul_of_pos_right (by linarith [hc]) hYpos
      exact (not_le.mpr hltE) (le_trans hle (hB ε hεpos' hεδ))
    obtain ⟨ε, hε⟩ := hfalse.exists
    exact hε.elim
