import Mathlib

theorem Conjectures.CenterManuscripts.RankWeakFromConnectedDiscAreaProportion : (((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ s in nhdsWithin (1 : ℂ) {1}ᶜ, L s ≠ 0) ∧ (∀ k : ℤ, ∀ M : ℝ, 0 < M → (k < (Module.finrank ℤ E.toAffine.Point : ℤ) → Filter.Tendsto (fun ε : ℝ => (MeasureTheory.volume {w : ℂ | w ∈ Metric.ball (1 : ℂ) ε ∧ ‖L w‖ ≤ M * ε ^ k}).toReal / (Real.pi * ε ^ 2)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 1)) ∧ ((Module.finrank ℤ E.toAffine.Point : ℤ) < k → Filter.Tendsto (fun ε : ℝ => (MeasureTheory.volume {w : ℂ | w ∈ Metric.ball (1 : ℂ) ε ∧ ‖L w‖ ≤ M * ε ^ k}).toReal / (Real.pi * ε ^ 2)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0)))) ∧ (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s)))) → ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point)) := by
  intro h
  obtain ⟨hsrc, hglob⟩ := h
  intro E hE
  obtain ⟨L, U, hUopen, hUconn, h1U, ⟨s0, hs0U, hs0re⟩, hLmer, hLagree, hLne, hArea⟩ := hsrc E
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
  have hball_ne : ∀ (a : ℂ) (r : ℝ), MeasureTheory.volume (Metric.ball a r) ≠ ⊤ := by
    intro a r
    rw [Complex.volume_ball]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
  have hvol : ∀ (a : ℂ) (r : ℝ), 0 ≤ r →
      (MeasureTheory.volume (Metric.ball a r)).toReal = Real.pi * r ^ 2 := by
    intro a r hr
    rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr]
    have hpi : (↑NNReal.pi : ENNReal).toReal = Real.pi := rfl
    rw [hpi]
    ring
  have ht : (0 : ℝ) < (1 / 2) ^ n := zpow_pos (by norm_num) n
  have hMApos : (0 : ℝ) < (‖g 1‖ / 2) * ((1 / 2) ^ n / (1 + (1 / 2) ^ n)) := by
    apply mul_pos (by linarith [hc])
    exact div_pos ht (by linarith [ht])
  have hMBpos : (0 : ℝ) < (2 * ‖g 1‖) * ((5 / 8 : ℝ) ^ n + (7 / 8 : ℝ) ^ n) := by
    apply mul_pos (by linarith [hc])
    have h5 : (0 : ℝ) < (5 / 8) ^ n := zpow_pos (by norm_num) n
    have h7 : (0 : ℝ) < (7 / 8) ^ n := zpow_pos (by norm_num) n
    linarith
  have hA : ∀ ε : ℝ, 0 < ε → ε < δ →
      (MeasureTheory.volume {w : ℂ | w ∈ Metric.ball (1 : ℂ) ε ∧
        ‖L w‖ ≤ ((‖g 1‖ / 2) * ((1 / 2) ^ n / (1 + (1 / 2) ^ n))) * ε ^ n}).toReal /
        (Real.pi * ε ^ 2) ≤ 1 / 4 := by
    intro ε hεpos hεδ
    have hsub : {w : ℂ | w ∈ Metric.ball (1 : ℂ) ε ∧
        ‖L w‖ ≤ ((‖g 1‖ / 2) * ((1 / 2) ^ n / (1 + (1 / 2) ^ n))) * ε ^ n} ⊆
        insert (1 : ℂ) (Metric.ball (1 : ℂ) (ε / 2)) := by
      intro w hw
      by_cases hw1 : w = 1
      · exact Or.inl hw1
      · refine Or.inr ?_
        have hρpos : 0 < dist w 1 := dist_pos.mpr hw1
        have hρε : dist w 1 < ε := hw.1
        have hb := (hbound w (lt_trans hρε hεδ) hw1).1
        have hlt : (‖g 1‖ / 2) * (dist w 1) ^ n <
            ((‖g 1‖ / 2) * ((1 / 2) ^ n / (1 + (1 / 2) ^ n))) * ε ^ n :=
          lt_of_lt_of_le hb hw.2
        have hfactor1 : (1 / 2 : ℝ) ^ n / (1 + (1 / 2) ^ n) < 1 := by
          rw [div_lt_one (by linarith [ht])]
          linarith [ht]
        have hfactort : (1 / 2 : ℝ) ^ n / (1 + (1 / 2) ^ n) < (1 / 2) ^ n :=
          div_lt_self ht (by linarith [ht])
        by_cases hn : n ≤ 0
        · exfalso
          have hpow_le : ε ^ n ≤ (dist w 1) ^ n := by
            have h1 : (dist w 1) ^ (-n) ≤ ε ^ (-n) :=
              zpow_le_zpow_left₀ (by omega) hρpos.le hρε.le
            have h2 := inv_anti₀ (zpow_pos hρpos (-n)) h1
            rwa [zpow_neg, zpow_neg, inv_inv, inv_inv] at h2
          have hMA_lt : (‖g 1‖ / 2) * ((1 / 2) ^ n / (1 + (1 / 2) ^ n)) < ‖g 1‖ / 2 := by
            have h1 := mul_lt_mul_of_pos_left hfactor1 (by linarith [hc] : (0 : ℝ) < ‖g 1‖ / 2)
            rwa [mul_one] at h1
          have hεpow : 0 < ε ^ n := zpow_pos hεpos n
          have h1 : (‖g 1‖ / 2) * ε ^ n ≤ (‖g 1‖ / 2) * (dist w 1) ^ n :=
            mul_le_mul_of_nonneg_left hpow_le (by linarith [hc])
          have h2 : ((‖g 1‖ / 2) * ((1 / 2) ^ n / (1 + (1 / 2) ^ n))) * ε ^ n <
              (‖g 1‖ / 2) * ε ^ n := mul_lt_mul_of_pos_right hMA_lt hεpow
          linarith
        · have hMA_lt : (‖g 1‖ / 2) * ((1 / 2) ^ n / (1 + (1 / 2) ^ n)) <
              (‖g 1‖ / 2) * (1 / 2) ^ n :=
            mul_lt_mul_of_pos_left hfactort (by linarith [hc])
          have hεpow : 0 < ε ^ n := zpow_pos hεpos n
          have h1 : (‖g 1‖ / 2) * (dist w 1) ^ n < (‖g 1‖ / 2) * (ε / 2) ^ n := by
            have h2 : ((‖g 1‖ / 2) * ((1 / 2) ^ n / (1 + (1 / 2) ^ n))) * ε ^ n <
                ((‖g 1‖ / 2) * (1 / 2) ^ n) * ε ^ n := mul_lt_mul_of_pos_right hMA_lt hεpow
            have h3 : ((‖g 1‖ / 2) * (1 / 2) ^ n) * ε ^ n = (‖g 1‖ / 2) * (ε / 2) ^ n := by
              rw [show ε / 2 = (1 / 2 : ℝ) * ε by ring, mul_zpow]
              ring
            linarith
          have hpow_lt : (dist w 1) ^ n < (ε / 2) ^ n :=
            lt_of_mul_lt_mul_left h1 (by linarith [hc] : (0 : ℝ) ≤ ‖g 1‖ / 2)
          by_contra hge
          have hge2 : ε / 2 ≤ dist w 1 := not_lt.mp hge
          have hle : (ε / 2) ^ n ≤ (dist w 1) ^ n :=
            zpow_le_zpow_left₀ (by omega) (by linarith [hεpos]) hge2
          linarith
    have hvolS : (MeasureTheory.volume {w : ℂ | w ∈ Metric.ball (1 : ℂ) ε ∧
        ‖L w‖ ≤ ((‖g 1‖ / 2) * ((1 / 2) ^ n / (1 + (1 / 2) ^ n))) * ε ^ n}).toReal ≤
        Real.pi * (ε / 2) ^ 2 := by
      have h1 : MeasureTheory.volume {w : ℂ | w ∈ Metric.ball (1 : ℂ) ε ∧
          ‖L w‖ ≤ ((‖g 1‖ / 2) * ((1 / 2) ^ n / (1 + (1 / 2) ^ n))) * ε ^ n} ≤
          MeasureTheory.volume (Metric.ball (1 : ℂ) (ε / 2)) := by
        refine le_trans (MeasureTheory.measure_mono hsub) ?_
        rw [Set.insert_eq]
        refine le_trans (MeasureTheory.measure_union_le _ _) ?_
        simp
      have h2 := ENNReal.toReal_mono (hball_ne 1 (ε / 2)) h1
      rwa [hvol 1 (ε / 2) (by linarith [hεpos])] at h2
    have hden : (0 : ℝ) < Real.pi * ε ^ 2 :=
      mul_pos Real.pi_pos (pow_pos hεpos 2)
    rw [div_le_iff₀ hden]
    have heq : Real.pi * (ε / 2) ^ 2 = (1 / 4) * (Real.pi * ε ^ 2) := by ring
    linarith
  have hB : ∀ ε : ℝ, 0 < ε → ε < δ →
      (1 : ℝ) / 64 ≤
      (MeasureTheory.volume {w : ℂ | w ∈ Metric.ball (1 : ℂ) ε ∧
        ‖L w‖ ≤ ((2 * ‖g 1‖) * ((5 / 8 : ℝ) ^ n + (7 / 8 : ℝ) ^ n)) * ε ^ n}).toReal /
        (Real.pi * ε ^ 2) := by
    intro ε hεpos hεδ
    have hcenter : dist (1 + (((3 * ε / 4 : ℝ)) : ℂ)) 1 = 3 * ε / 4 := by
      have h1 : (1 + (((3 * ε / 4 : ℝ)) : ℂ)) - 1 = (((3 * ε / 4 : ℝ)) : ℂ) := by ring
      rw [dist_eq_norm, h1, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hεpos])]
    have hsub : Metric.ball (1 + (((3 * ε / 4 : ℝ)) : ℂ)) (ε / 8) ⊆
        {w : ℂ | w ∈ Metric.ball (1 : ℂ) ε ∧
          ‖L w‖ ≤ ((2 * ‖g 1‖) * ((5 / 8 : ℝ) ^ n + (7 / 8 : ℝ) ^ n)) * ε ^ n} := by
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
      refine ⟨hρε, ?_⟩
      have hb := (hbound w (lt_trans hρε hεδ) hw1).2
      have hεpow : 0 < ε ^ n := zpow_pos hεpos n
      have hpow_le : (dist w 1) ^ n ≤ ((5 / 8 : ℝ) ^ n + (7 / 8 : ℝ) ^ n) * ε ^ n := by
        by_cases hn : 0 ≤ n
        · have h1 : (dist w 1) ^ n ≤ (7 * ε / 8) ^ n :=
            zpow_le_zpow_left₀ hn dist_nonneg hρ_up.le
          have h2 : (7 * ε / 8 : ℝ) ^ n = (7 / 8) ^ n * ε ^ n := by
            rw [show 7 * ε / 8 = (7 / 8 : ℝ) * ε by ring, mul_zpow]
          have h3 : (7 / 8 : ℝ) ^ n * ε ^ n ≤
              ((5 / 8 : ℝ) ^ n + (7 / 8 : ℝ) ^ n) * ε ^ n := by
            apply mul_le_mul_of_nonneg_right _ hεpow.le
            have h5 : (0 : ℝ) < (5 / 8) ^ n := zpow_pos (by norm_num) n
            linarith
          linarith
        · have h1 : (dist w 1) ^ n ≤ (5 * ε / 8) ^ n := by
            have hpos5 : (0 : ℝ) < 5 * ε / 8 := by linarith [hεpos]
            have h2 : (5 * ε / 8) ^ (-n) ≤ (dist w 1) ^ (-n) :=
              zpow_le_zpow_left₀ (by omega) hpos5.le hρ_low.le
            have h3 := inv_anti₀ (zpow_pos hpos5 (-n)) h2
            rwa [zpow_neg, zpow_neg, inv_inv, inv_inv] at h3
          have h2 : (5 * ε / 8 : ℝ) ^ n = (5 / 8) ^ n * ε ^ n := by
            rw [show 5 * ε / 8 = (5 / 8 : ℝ) * ε by ring, mul_zpow]
          have h3 : (5 / 8 : ℝ) ^ n * ε ^ n ≤
              ((5 / 8 : ℝ) ^ n + (7 / 8 : ℝ) ^ n) * ε ^ n := by
            apply mul_le_mul_of_nonneg_right _ hεpow.le
            have h7 : (0 : ℝ) < (7 / 8) ^ n := zpow_pos (by norm_num) n
            linarith
          linarith
      have h1 : (2 * ‖g 1‖) * (dist w 1) ^ n ≤
          ((2 * ‖g 1‖) * ((5 / 8 : ℝ) ^ n + (7 / 8 : ℝ) ^ n)) * ε ^ n := by
        have h2 := mul_le_mul_of_nonneg_left hpow_le (by linarith [hc] : (0 : ℝ) ≤ 2 * ‖g 1‖)
        have h3 : (2 * ‖g 1‖) * (((5 / 8 : ℝ) ^ n + (7 / 8 : ℝ) ^ n) * ε ^ n) =
            ((2 * ‖g 1‖) * ((5 / 8 : ℝ) ^ n + (7 / 8 : ℝ) ^ n)) * ε ^ n := by ring
        linarith
      exact le_trans hb.le h1
    have hvolS : Real.pi * (ε / 8) ^ 2 ≤
        (MeasureTheory.volume {w : ℂ | w ∈ Metric.ball (1 : ℂ) ε ∧
          ‖L w‖ ≤ ((2 * ‖g 1‖) * ((5 / 8 : ℝ) ^ n + (7 / 8 : ℝ) ^ n)) * ε ^ n}).toReal := by
      have hS_ne : MeasureTheory.volume {w : ℂ | w ∈ Metric.ball (1 : ℂ) ε ∧
          ‖L w‖ ≤ ((2 * ‖g 1‖) * ((5 / 8 : ℝ) ^ n + (7 / 8 : ℝ) ^ n)) * ε ^ n} ≠ ⊤ := by
        refine ne_top_of_le_ne_top (hball_ne 1 ε) ?_
        apply MeasureTheory.measure_mono
        intro w hw
        exact hw.1
      have h1 : MeasureTheory.volume (Metric.ball (1 + (((3 * ε / 4 : ℝ)) : ℂ)) (ε / 8)) ≤
          MeasureTheory.volume {w : ℂ | w ∈ Metric.ball (1 : ℂ) ε ∧
            ‖L w‖ ≤ ((2 * ‖g 1‖) * ((5 / 8 : ℝ) ^ n + (7 / 8 : ℝ) ^ n)) * ε ^ n} :=
        MeasureTheory.measure_mono hsub
      have h2 := ENNReal.toReal_mono hS_ne h1
      rwa [hvol _ (ε / 8) (by linarith [hεpos])] at h2
    have hden : (0 : ℝ) < Real.pi * ε ^ 2 :=
      mul_pos Real.pi_pos (pow_pos hεpos 2)
    rw [le_div_iff₀ hden]
    have heq : Real.pi * (ε / 8) ^ 2 = (1 / 64) * (Real.pi * ε ^ 2) := by ring
    linarith
  rcases lt_trichotomy n (Module.finrank ℤ E.toAffine.Point : ℤ) with hlt | heq | hgt
  · have hev := ((hArea n _ hMApos).1 hlt).eventually
      (eventually_gt_nhds (by norm_num : (1 / 4 : ℝ) < 1))
    have hfalse : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), False := by
      filter_upwards [self_mem_nhdsWithin, hδev, hev] with ε hεpos hεδ hgt1
      have hεpos' : 0 < ε := hεpos
      have hb := hA ε hεpos' hεδ
      have hgt1' : (1 / 4 : ℝ) <
          (MeasureTheory.volume {w : ℂ | w ∈ Metric.ball (1 : ℂ) ε ∧
            ‖L w‖ ≤ ((‖g 1‖ / 2) * ((1 / 2) ^ n / (1 + (1 / 2) ^ n))) * ε ^ n}).toReal /
            (Real.pi * ε ^ 2) := hgt1
      linarith
    obtain ⟨ε, hε⟩ := hfalse.exists
    exact hε.elim
  · rw [horder2, horder, heq]
    exact WithTop.coe_natCast _
  · have hev := ((hArea n _ hMBpos).2 hgt).eventually
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 64))
    have hfalse : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), False := by
      filter_upwards [self_mem_nhdsWithin, hδev, hev] with ε hεpos hεδ hlt1
      have hεpos' : 0 < ε := hεpos
      have hb := hB ε hεpos' hεδ
      have hlt1' :
          (MeasureTheory.volume {w : ℂ | w ∈ Metric.ball (1 : ℂ) ε ∧
            ‖L w‖ ≤ ((2 * ‖g 1‖) * ((5 / 8 : ℝ) ^ n + (7 / 8 : ℝ) ^ n)) * ε ^ n}).toReal /
            (Real.pi * ε ^ 2) < 1 / 64 := hlt1
      linarith
    obtain ⟨ε, hε⟩ := hfalse.exists
    exact hε.elim
