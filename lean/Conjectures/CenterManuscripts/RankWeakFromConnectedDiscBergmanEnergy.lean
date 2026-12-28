import Mathlib

theorem Conjectures.CenterManuscripts.RankWeakFromConnectedDiscBergmanEnergy : (((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ s in nhdsWithin (1 : ℂ) {1}ᶜ, L s ≠ 0) ∧ (∀ k : ℤ, ∀ M : ℝ, 0 < M → (k < (Module.finrank ℤ E.toAffine.Point : ℤ) → ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), MeasureTheory.lintegral (MeasureTheory.volume.restrict (Metric.ball (1 : ℂ) ε \ {1})) (fun w => ENNReal.ofReal (‖L w‖ ^ 2)) ≤ ENNReal.ofReal (M * ((ε ^ k) ^ 2 * ε ^ 2))) ∧ ((Module.finrank ℤ E.toAffine.Point : ℤ) < k → ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ENNReal.ofReal (M * ((ε ^ k) ^ 2 * ε ^ 2)) ≤ MeasureTheory.lintegral (MeasureTheory.volume.restrict (Metric.ball (1 : ℂ) ε \ {1})) (fun w => ENNReal.ofReal (‖L w‖ ^ 2))))) ∧ (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s)))) → ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point)) := by
  intro h
  obtain ⟨hsrc, hglob⟩ := h
  intro E hE
  obtain ⟨L, U, hUopen, hUconn, h1U, ⟨s0, hs0U, hs0re⟩, hLmer, hLagree, hLne, hEnergy⟩ := hsrc E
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
  have hδev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε < δ :=
    (eventually_lt_nhds hδpos).filter_mono nhdsWithin_le_nhds
  have hminpos : 0 < min ((5 / 8 : ℝ) ^ n) ((7 / 8 : ℝ) ^ n) :=
    lt_min (zpow_pos (by norm_num) n) (zpow_pos (by norm_num) n)
  have hCApos : 0 < Real.pi / 64 * (‖g 1‖ / 2) ^ 2 *
      (min ((5 / 8 : ℝ) ^ n) ((7 / 8 : ℝ) ^ n)) ^ 2 :=
    mul_pos (mul_pos (by positivity) (pow_pos (by linarith [hc]) 2))
      (pow_pos hminpos 2)
  have hCBpos : 0 < Real.pi * (2 * ‖g 1‖) ^ 2 :=
    mul_pos Real.pi_pos (pow_pos (by linarith [hc]) 2)
  have hMApos : 0 < Real.pi / 128 * (‖g 1‖ / 2) ^ 2 *
      (min ((5 / 8 : ℝ) ^ n) ((7 / 8 : ℝ) ^ n)) ^ 2 :=
    mul_pos (mul_pos (by positivity) (pow_pos (by linarith [hc]) 2))
      (pow_pos hminpos 2)
  have hMBpos : 0 < 2 * Real.pi * (2 * ‖g 1‖) ^ 2 := by
    have h1 : 0 < 2 * Real.pi := by positivity
    exact mul_pos h1 (pow_pos (by linarith [hc]) 2)
  have hball_ne : ∀ (a : ℂ) (r : ℝ), MeasureTheory.volume (Metric.ball a r) ≠ ⊤ := by
    intro a r
    rw [Complex.volume_ball]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
  have hvolE : ∀ (a : ℂ) (r : ℝ), 0 ≤ r →
      MeasureTheory.volume (Metric.ball a r) =
        ENNReal.ofReal (Real.pi * r ^ 2) := by
    intro a r hr
    have hto : (MeasureTheory.volume (Metric.ball a r)).toReal =
        Real.pi * r ^ 2 := by
      rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hr]
      have hpi : (↑NNReal.pi : ENNReal).toReal = Real.pi := rfl
      rw [hpi]
      ring
    rw [← hto]
    exact (ENNReal.ofReal_toReal (hball_ne a r)).symm
  have hA : ∀ ε : ℝ, 0 < ε → ε < δ →
      ENNReal.ofReal ((Real.pi / 64 * (‖g 1‖ / 2) ^ 2 *
        (min ((5 / 8 : ℝ) ^ n) ((7 / 8 : ℝ) ^ n)) ^ 2) *
        ((ε ^ n) ^ 2 * ε ^ 2)) ≤
      MeasureTheory.lintegral
        (MeasureTheory.volume.restrict (Metric.ball (1 : ℂ) ε \ {1}))
        (fun w => ENNReal.ofReal (‖L w‖ ^ 2)) := by
    intro ε hεpos hεδ
    have hcenter : dist (1 + (((3 * ε / 4 : ℝ)) : ℂ)) 1 = 3 * ε / 4 := by
      have h1 : (1 + (((3 * ε / 4 : ℝ)) : ℂ)) - 1 = (((3 * ε / 4 : ℝ)) : ℂ) := by ring
      rw [dist_eq_norm, h1, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hεpos])]
    have hsub : Metric.ball (1 + (((3 * ε / 4 : ℝ)) : ℂ)) (ε / 8) ⊆
        Metric.ball (1 : ℂ) ε \ {1} := by
      intro w hw
      have hdist_c : dist w (1 + (((3 * ε / 4 : ℝ)) : ℂ)) < ε / 8 := hw
      have hρ_up : dist w 1 < 7 * ε / 8 := by
        have h1 := dist_triangle w (1 + (((3 * ε / 4 : ℝ)) : ℂ)) 1
        rw [hcenter] at h1
        linarith
      have hρ_low : 5 * ε / 8 < dist w 1 := by
        have h1 := dist_triangle (1 + (((3 * ε / 4 : ℝ)) : ℂ)) w 1
        rw [hcenter, dist_comm (1 + (((3 * ε / 4 : ℝ)) : ℂ)) w] at h1
        linarith
      have hw1 : w ≠ 1 := by
        intro hw1
        rw [hw1, dist_self] at hρ_low
        linarith [hεpos]
      exact ⟨show dist w 1 < ε by linarith [hεpos], by simpa using hw1⟩
    have hpoint : ∀ w ∈ Metric.ball (1 + (((3 * ε / 4 : ℝ)) : ℂ)) (ε / 8),
        ENNReal.ofReal ((‖g 1‖ / 2) ^ 2 *
          (min ((5 / 8 : ℝ) ^ n) ((7 / 8 : ℝ) ^ n)) ^ 2 * (ε ^ n) ^ 2) ≤
        ENNReal.ofReal (‖L w‖ ^ 2) := by
      intro w hw
      have hdist_c : dist w (1 + (((3 * ε / 4 : ℝ)) : ℂ)) < ε / 8 := hw
      have hρ_up : dist w 1 < 7 * ε / 8 := by
        have h1 := dist_triangle w (1 + (((3 * ε / 4 : ℝ)) : ℂ)) 1
        rw [hcenter] at h1
        linarith
      have hρ_low : 5 * ε / 8 < dist w 1 := by
        have h1 := dist_triangle (1 + (((3 * ε / 4 : ℝ)) : ℂ)) w 1
        rw [hcenter, dist_comm (1 + (((3 * ε / 4 : ℝ)) : ℂ)) w] at h1
        linarith
      have hw1 : w ≠ 1 := by
        intro hw1
        rw [hw1, dist_self] at hρ_low
        linarith [hεpos]
      have hρε : dist w 1 < ε := by linarith [hεpos]
      have hb := (hbound w (lt_trans hρε hεδ) hw1).1
      have hεpow : 0 < ε ^ n := zpow_pos hεpos n
      have hρpow : min ((5 / 8 : ℝ) ^ n) ((7 / 8 : ℝ) ^ n) * ε ^ n ≤
          (dist w 1) ^ n := by
        by_cases hn : 0 ≤ n
        · have h1 : (5 * ε / 8) ^ n ≤ (dist w 1) ^ n :=
            zpow_le_zpow_left₀ hn (by linarith [hεpos]) hρ_low.le
          have h2 : (5 * ε / 8 : ℝ) ^ n = (5 / 8) ^ n * ε ^ n := by
            rw [show 5 * ε / 8 = (5 / 8 : ℝ) * ε by ring, mul_zpow]
          have h3 : min ((5 / 8 : ℝ) ^ n) ((7 / 8 : ℝ) ^ n) * ε ^ n ≤
              (5 / 8) ^ n * ε ^ n :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hεpow.le
          linarith
        · have h1 : (7 * ε / 8) ^ n ≤ (dist w 1) ^ n := by
            have hpos7 : (0 : ℝ) < 7 * ε / 8 := by linarith [hεpos]
            have hρpos : 0 < dist w 1 := dist_pos.mpr hw1
            have h2 : (dist w 1) ^ (-n) ≤ (7 * ε / 8) ^ (-n) :=
              zpow_le_zpow_left₀ (by omega) hρpos.le hρ_up.le
            have h3 := inv_anti₀ (zpow_pos hρpos (-n)) h2
            rwa [zpow_neg, zpow_neg, inv_inv, inv_inv] at h3
          have h2 : (7 * ε / 8 : ℝ) ^ n = (7 / 8) ^ n * ε ^ n := by
            rw [show 7 * ε / 8 = (7 / 8 : ℝ) * ε by ring, mul_zpow]
          have h3 : min ((5 / 8 : ℝ) ^ n) ((7 / 8 : ℝ) ^ n) * ε ^ n ≤
              (7 / 8) ^ n * ε ^ n :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hεpow.le
          linarith
      have hlow : (‖g 1‖ / 2) *
          (min ((5 / 8 : ℝ) ^ n) ((7 / 8 : ℝ) ^ n) * ε ^ n) ≤ ‖L w‖ :=
        le_trans (mul_le_mul_of_nonneg_left hρpow (by linarith [hc])) hb.le
      have hlowpos : 0 ≤ (‖g 1‖ / 2) *
          (min ((5 / 8 : ℝ) ^ n) ((7 / 8 : ℝ) ^ n) * ε ^ n) :=
        mul_nonneg (by linarith [hc]) (mul_nonneg hminpos.le hεpow.le)
      have hsq : ((‖g 1‖ / 2) *
          (min ((5 / 8 : ℝ) ^ n) ((7 / 8 : ℝ) ^ n) * ε ^ n)) ^ 2 ≤
          ‖L w‖ ^ 2 :=
        pow_le_pow_left₀ hlowpos hlow 2
      apply ENNReal.ofReal_le_ofReal
      have heq : (‖g 1‖ / 2) ^ 2 *
          (min ((5 / 8 : ℝ) ^ n) ((7 / 8 : ℝ) ^ n)) ^ 2 * (ε ^ n) ^ 2 =
          ((‖g 1‖ / 2) *
            (min ((5 / 8 : ℝ) ^ n) ((7 / 8 : ℝ) ^ n) * ε ^ n)) ^ 2 := by ring
      rw [heq]
      exact hsq
    calc ENNReal.ofReal ((Real.pi / 64 * (‖g 1‖ / 2) ^ 2 *
            (min ((5 / 8 : ℝ) ^ n) ((7 / 8 : ℝ) ^ n)) ^ 2) *
            ((ε ^ n) ^ 2 * ε ^ 2))
        = MeasureTheory.volume
            (Metric.ball (1 + (((3 * ε / 4 : ℝ)) : ℂ)) (ε / 8)) *
            ENNReal.ofReal ((‖g 1‖ / 2) ^ 2 *
              (min ((5 / 8 : ℝ) ^ n) ((7 / 8 : ℝ) ^ n)) ^ 2 * (ε ^ n) ^ 2) := by
          rw [hvolE _ _ (by linarith [hεpos]),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
      _ = MeasureTheory.lintegral
            (MeasureTheory.volume.restrict
              (Metric.ball (1 + (((3 * ε / 4 : ℝ)) : ℂ)) (ε / 8)))
            (fun _ => ENNReal.ofReal ((‖g 1‖ / 2) ^ 2 *
              (min ((5 / 8 : ℝ) ^ n) ((7 / 8 : ℝ) ^ n)) ^ 2 * (ε ^ n) ^ 2)) := by
          rw [MeasureTheory.lintegral_const,
            MeasureTheory.Measure.restrict_apply_univ, mul_comm]
      _ ≤ MeasureTheory.lintegral
            (MeasureTheory.volume.restrict
              (Metric.ball (1 + (((3 * ε / 4 : ℝ)) : ℂ)) (ε / 8)))
            (fun w => ENNReal.ofReal (‖L w‖ ^ 2)) :=
          MeasureTheory.lintegral_mono_ae
            ((MeasureTheory.ae_restrict_mem measurableSet_ball).mono hpoint)
      _ ≤ MeasureTheory.lintegral
            (MeasureTheory.volume.restrict (Metric.ball (1 : ℂ) ε \ {1}))
            (fun w => ENNReal.ofReal (‖L w‖ ^ 2)) :=
          MeasureTheory.lintegral_mono_set hsub
  have hB : ∀ ε : ℝ, 0 < ε → ε < δ → 0 ≤ n →
      MeasureTheory.lintegral
        (MeasureTheory.volume.restrict (Metric.ball (1 : ℂ) ε \ {1}))
        (fun w => ENNReal.ofReal (‖L w‖ ^ 2)) ≤
      ENNReal.ofReal ((Real.pi * (2 * ‖g 1‖) ^ 2) * ((ε ^ n) ^ 2 * ε ^ 2)) := by
    intro ε hεpos hεδ hn
    have hpoint : ∀ w ∈ Metric.ball (1 : ℂ) ε \ {1},
        ENNReal.ofReal (‖L w‖ ^ 2) ≤
        ENNReal.ofReal ((2 * ‖g 1‖) ^ 2 * (ε ^ n) ^ 2) := by
      intro w hw
      have hρε : dist w 1 < ε := hw.1
      have hw1 : w ≠ 1 := by simpa using hw.2
      have hb := (hbound w (lt_trans hρε hεδ) hw1).2
      have hρpow : (dist w 1) ^ n ≤ ε ^ n :=
        zpow_le_zpow_left₀ hn dist_nonneg hρε.le
      have hup : ‖L w‖ ≤ (2 * ‖g 1‖) * ε ^ n :=
        le_trans hb.le
          (mul_le_mul_of_nonneg_left hρpow (by linarith [hc]))
      have hsq : ‖L w‖ ^ 2 ≤ ((2 * ‖g 1‖) * ε ^ n) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hup 2
      apply ENNReal.ofReal_le_ofReal
      have heq : (2 * ‖g 1‖) ^ 2 * (ε ^ n) ^ 2 =
          ((2 * ‖g 1‖) * ε ^ n) ^ 2 := by ring
      rw [heq]
      exact hsq
    have hmeas : MeasurableSet (Metric.ball (1 : ℂ) ε \ {1}) :=
      measurableSet_ball.diff (measurableSet_singleton 1)
    calc MeasureTheory.lintegral
            (MeasureTheory.volume.restrict (Metric.ball (1 : ℂ) ε \ {1}))
            (fun w => ENNReal.ofReal (‖L w‖ ^ 2))
        ≤ MeasureTheory.lintegral
            (MeasureTheory.volume.restrict (Metric.ball (1 : ℂ) ε \ {1}))
            (fun _ => ENNReal.ofReal ((2 * ‖g 1‖) ^ 2 * (ε ^ n) ^ 2)) :=
          MeasureTheory.lintegral_mono_ae
            ((MeasureTheory.ae_restrict_mem hmeas).mono hpoint)
      _ = MeasureTheory.volume (Metric.ball (1 : ℂ) ε \ {1}) *
            ENNReal.ofReal ((2 * ‖g 1‖) ^ 2 * (ε ^ n) ^ 2) := by
          rw [MeasureTheory.lintegral_const,
            MeasureTheory.Measure.restrict_apply_univ, mul_comm]
      _ ≤ MeasureTheory.volume (Metric.ball (1 : ℂ) ε) *
            ENNReal.ofReal ((2 * ‖g 1‖) ^ 2 * (ε ^ n) ^ 2) :=
          by
            gcongr
            exact Set.diff_subset
      _ = ENNReal.ofReal ((Real.pi * (2 * ‖g 1‖) ^ 2) *
            ((ε ^ n) ^ 2 * ε ^ 2)) := by
          rw [hvolE _ _ hεpos.le, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  rcases lt_trichotomy n (Module.finrank ℤ E.toAffine.Point : ℤ) with hlt | heq | hgt
  · have hev := (hEnergy n _ hMApos).1 hlt
    have hfalse : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), False := by
      filter_upwards [self_mem_nhdsWithin, hδev, hev] with ε hεpos hεδ hle
      have hεpos' : 0 < ε := hεpos
      have hYpos : 0 < (ε ^ n) ^ 2 * ε ^ 2 :=
        mul_pos (pow_pos (zpow_pos hεpos' n) 2) (pow_pos hεpos' 2)
      have hltE : ENNReal.ofReal ((Real.pi / 128 * (‖g 1‖ / 2) ^ 2 *
            (min ((5 / 8 : ℝ) ^ n) ((7 / 8 : ℝ) ^ n)) ^ 2) *
            ((ε ^ n) ^ 2 * ε ^ 2)) <
          ENNReal.ofReal ((Real.pi / 64 * (‖g 1‖ / 2) ^ 2 *
            (min ((5 / 8 : ℝ) ^ n) ((7 / 8 : ℝ) ^ n)) ^ 2) *
            ((ε ^ n) ^ 2 * ε ^ 2)) := by
        rw [ENNReal.ofReal_lt_ofReal_iff (mul_pos hCApos hYpos)]
        have heq2 : (Real.pi / 128 * (‖g 1‖ / 2) ^ 2 *
              (min ((5 / 8 : ℝ) ^ n) ((7 / 8 : ℝ) ^ n)) ^ 2) *
              ((ε ^ n) ^ 2 * ε ^ 2) =
            ((Real.pi / 64 * (‖g 1‖ / 2) ^ 2 *
              (min ((5 / 8 : ℝ) ^ n) ((7 / 8 : ℝ) ^ n)) ^ 2) *
              ((ε ^ n) ^ 2 * ε ^ 2)) / 2 := by ring
        rw [heq2]
        linarith [mul_pos hCApos hYpos]
      exact (not_le.mpr hltE) (le_trans (hA ε hεpos' hεδ) hle)
    obtain ⟨ε, hε⟩ := hfalse.exists
    exact hε.elim
  · rw [horder2, horder, heq]
    exact WithTop.coe_natCast _
  · have hev := (hEnergy n _ hMBpos).2 hgt
    have hrank : 0 ≤ (Module.finrank ℤ E.toAffine.Point : ℤ) := by
      exact_mod_cast Nat.zero_le _
    have hfalse : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), False := by
      filter_upwards [self_mem_nhdsWithin, hδev, hev] with ε hεpos hεδ hle
      have hεpos' : 0 < ε := hεpos
      have hYpos : 0 < (ε ^ n) ^ 2 * ε ^ 2 :=
        mul_pos (pow_pos (zpow_pos hεpos' n) 2) (pow_pos hεpos' 2)
      have hltE : ENNReal.ofReal ((Real.pi * (2 * ‖g 1‖) ^ 2) *
            ((ε ^ n) ^ 2 * ε ^ 2)) <
          ENNReal.ofReal ((2 * Real.pi * (2 * ‖g 1‖) ^ 2) *
            ((ε ^ n) ^ 2 * ε ^ 2)) := by
        rw [ENNReal.ofReal_lt_ofReal_iff
          (mul_pos hMBpos hYpos)]
        have heq2 : (2 * Real.pi * (2 * ‖g 1‖) ^ 2) *
              ((ε ^ n) ^ 2 * ε ^ 2) =
            2 * ((Real.pi * (2 * ‖g 1‖) ^ 2) * ((ε ^ n) ^ 2 * ε ^ 2)) := by
          ring
        rw [heq2]
        linarith [mul_pos hCBpos hYpos]
      exact (not_le.mpr hltE)
        (le_trans hle (hB ε hεpos' hεδ (by omega)))
    obtain ⟨ε, hε⟩ := hfalse.exists
    exact hε.elim
