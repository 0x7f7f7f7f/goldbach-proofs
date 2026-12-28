import Mathlib

theorem Conjectures.CenterManuscripts.RankWeakFromConnectedDiameterModulusIntegral : (((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ s in nhdsWithin (1 : ℂ) {1}ᶜ, L s ≠ 0) ∧ (∀ k : ℤ, ∀ M : ℝ, 0 < M → (k < (Module.finrank ℤ E.toAffine.Point : ℤ) → ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), MeasureTheory.lintegral (MeasureTheory.volume.restrict (Set.Ioo (-ε) ε \ {0})) (fun t : ℝ => ENNReal.ofReal ‖L (1 + (t : ℂ))‖) ≤ ENNReal.ofReal (M * (ε ^ k * ε))) ∧ ((Module.finrank ℤ E.toAffine.Point : ℤ) < k → ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ENNReal.ofReal (M * (ε ^ k * ε)) ≤ MeasureTheory.lintegral (MeasureTheory.volume.restrict (Set.Ioo (-ε) ε \ {0})) (fun t : ℝ => ENNReal.ofReal ‖L (1 + (t : ℂ))‖)))) ∧ (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s)))) → ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point)) := by
  intro h
  obtain ⟨hsrc, hglob⟩ := h
  intro E hE
  obtain ⟨L, U, hUopen, hUconn, h1U, ⟨s0, hs0U, hs0re⟩, hLmer, hLagree, hLne, hDiam⟩ := hsrc E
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
  have hminpos : 0 < min ((1 / 2 : ℝ) ^ n) ((3 / 4 : ℝ) ^ n) :=
    lt_min (zpow_pos (by norm_num) n) (zpow_pos (by norm_num) n)
  have hCApos : 0 < ‖g 1‖ / 8 * min ((1 / 2 : ℝ) ^ n) ((3 / 4 : ℝ) ^ n) :=
    mul_pos (by linarith [hc]) hminpos
  have hMApos : 0 < ‖g 1‖ / 16 * min ((1 / 2 : ℝ) ^ n) ((3 / 4 : ℝ) ^ n) :=
    mul_pos (by linarith [hc]) hminpos
  have hCBpos : 0 < 4 * ‖g 1‖ := by linarith [hc]
  have hMBpos : 0 < 8 * ‖g 1‖ := by linarith [hc]
  have hA : ∀ ε : ℝ, 0 < ε → ε < δ →
      ENNReal.ofReal ((‖g 1‖ / 8 * min ((1 / 2 : ℝ) ^ n) ((3 / 4 : ℝ) ^ n)) *
        (ε ^ n * ε)) ≤
      MeasureTheory.lintegral
        (MeasureTheory.volume.restrict (Set.Ioo (-ε) ε \ {0}))
        (fun t : ℝ => ENNReal.ofReal ‖L (1 + (t : ℂ))‖) := by
    intro ε hεpos hεδ
    have hsub : Set.Ioo (ε / 2) (3 * ε / 4) ⊆ Set.Ioo (-ε) ε \ {0} := by
      intro t ht
      obtain ⟨ht1, ht2⟩ := ht
      refine ⟨⟨by linarith [hεpos], by linarith [hεpos]⟩, ?_⟩
      simp only [Set.mem_singleton_iff]
      linarith [hεpos]
    have hpoint : ∀ t ∈ Set.Ioo (ε / 2) (3 * ε / 4),
        ENNReal.ofReal ((‖g 1‖ / 2) *
          min ((1 / 2 : ℝ) ^ n) ((3 / 4 : ℝ) ^ n) * ε ^ n) ≤
        ENNReal.ofReal ‖L (1 + (t : ℂ))‖ := by
      intro t ht
      obtain ⟨ht1, ht2⟩ := ht
      have htpos : 0 < t := by linarith [hεpos]
      have hw1 : (1 + (t : ℂ)) ≠ 1 := by
        intro hw
        have h2 : (t : ℂ) = 0 := by
          have h3 := congrArg (fun z : ℂ => z - 1) hw
          simpa using h3
        have h4 : t = 0 := by exact_mod_cast h2
        linarith
      have hρ : dist (1 + (t : ℂ)) 1 = t := by
        rw [hdist t, abs_of_pos htpos]
      have hb := (hbound (1 + (t : ℂ))
        (by rw [hρ]; linarith [hεpos]) hw1).1
      rw [hρ] at hb
      have hεpow : 0 < ε ^ n := zpow_pos hεpos n
      have htpow : min ((1 / 2 : ℝ) ^ n) ((3 / 4 : ℝ) ^ n) * ε ^ n ≤ t ^ n := by
        by_cases hn : 0 ≤ n
        · have h1 : (ε / 2) ^ n ≤ t ^ n :=
            zpow_le_zpow_left₀ hn (by linarith [hεpos]) ht1.le
          have h2 : (ε / 2 : ℝ) ^ n = (1 / 2) ^ n * ε ^ n := by
            rw [show ε / 2 = (1 / 2 : ℝ) * ε by ring, mul_zpow]
          have h3 : min ((1 / 2 : ℝ) ^ n) ((3 / 4 : ℝ) ^ n) * ε ^ n ≤
              (1 / 2) ^ n * ε ^ n :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hεpow.le
          linarith
        · have h1 : (3 * ε / 4) ^ n ≤ t ^ n := by
            have hpos34 : (0 : ℝ) < 3 * ε / 4 := by linarith [hεpos]
            have h2 : t ^ (-n) ≤ (3 * ε / 4) ^ (-n) :=
              zpow_le_zpow_left₀ (by omega) htpos.le ht2.le
            have h3 := inv_anti₀ (zpow_pos htpos (-n)) h2
            rwa [zpow_neg, zpow_neg, inv_inv, inv_inv] at h3
          have h2 : (3 * ε / 4 : ℝ) ^ n = (3 / 4) ^ n * ε ^ n := by
            rw [show 3 * ε / 4 = (3 / 4 : ℝ) * ε by ring, mul_zpow]
          have h3 : min ((1 / 2 : ℝ) ^ n) ((3 / 4 : ℝ) ^ n) * ε ^ n ≤
              (3 / 4) ^ n * ε ^ n :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hεpow.le
          linarith
      have hlow : (‖g 1‖ / 2) *
          (min ((1 / 2 : ℝ) ^ n) ((3 / 4 : ℝ) ^ n) * ε ^ n) ≤
          ‖L (1 + (t : ℂ))‖ :=
        le_trans (mul_le_mul_of_nonneg_left htpow (by linarith [hc])) hb.le
      apply ENNReal.ofReal_le_ofReal
      have heq : (‖g 1‖ / 2) * min ((1 / 2 : ℝ) ^ n) ((3 / 4 : ℝ) ^ n) * ε ^ n =
          (‖g 1‖ / 2) * (min ((1 / 2 : ℝ) ^ n) ((3 / 4 : ℝ) ^ n) * ε ^ n) := by ring
      rw [heq]
      exact hlow
    calc ENNReal.ofReal ((‖g 1‖ / 8 * min ((1 / 2 : ℝ) ^ n) ((3 / 4 : ℝ) ^ n)) *
            (ε ^ n * ε))
        = MeasureTheory.volume (Set.Ioo (ε / 2) (3 * ε / 4)) *
            ENNReal.ofReal ((‖g 1‖ / 2) *
              min ((1 / 2 : ℝ) ^ n) ((3 / 4 : ℝ) ^ n) * ε ^ n) := by
          rw [Real.volume_Ioo, ← ENNReal.ofReal_mul (by linarith [hεpos])]
          congr 1
          ring
      _ = MeasureTheory.lintegral
            (MeasureTheory.volume.restrict (Set.Ioo (ε / 2) (3 * ε / 4)))
            (fun _ : ℝ => ENNReal.ofReal ((‖g 1‖ / 2) *
              min ((1 / 2 : ℝ) ^ n) ((3 / 4 : ℝ) ^ n) * ε ^ n)) := by
          rw [MeasureTheory.lintegral_const,
            MeasureTheory.Measure.restrict_apply_univ, mul_comm]
      _ ≤ MeasureTheory.lintegral
            (MeasureTheory.volume.restrict (Set.Ioo (ε / 2) (3 * ε / 4)))
            (fun t : ℝ => ENNReal.ofReal ‖L (1 + (t : ℂ))‖) :=
          MeasureTheory.lintegral_mono_ae
            ((MeasureTheory.ae_restrict_mem measurableSet_Ioo).mono hpoint)
      _ ≤ MeasureTheory.lintegral
            (MeasureTheory.volume.restrict (Set.Ioo (-ε) ε \ {0}))
            (fun t : ℝ => ENNReal.ofReal ‖L (1 + (t : ℂ))‖) :=
          MeasureTheory.lintegral_mono_set hsub
  have hB : ∀ ε : ℝ, 0 < ε → ε < δ → 0 ≤ n →
      MeasureTheory.lintegral
        (MeasureTheory.volume.restrict (Set.Ioo (-ε) ε \ {0}))
        (fun t : ℝ => ENNReal.ofReal ‖L (1 + (t : ℂ))‖) ≤
      ENNReal.ofReal ((4 * ‖g 1‖) * (ε ^ n * ε)) := by
    intro ε hεpos hεδ hn
    have hpoint : ∀ t ∈ Set.Ioo (-ε) ε \ {0},
        ENNReal.ofReal ‖L (1 + (t : ℂ))‖ ≤
        ENNReal.ofReal ((2 * ‖g 1‖) * ε ^ n) := by
      intro t ht
      obtain ⟨⟨ht1, ht2⟩, ht0⟩ := ht
      have htne : t ≠ 0 := by simpa using ht0
      have hw1 : (1 + (t : ℂ)) ≠ 1 := by
        intro hw
        have h2 : (t : ℂ) = 0 := by
          have h3 := congrArg (fun z : ℂ => z - 1) hw
          simpa using h3
        exact htne (by exact_mod_cast h2)
      have hρlt : dist (1 + (t : ℂ)) 1 < ε := by
        rw [hdist t]
        exact abs_lt.mpr ⟨ht1, ht2⟩
      have hb := (hbound (1 + (t : ℂ)) (lt_trans hρlt hεδ) hw1).2
      have hρpow : (dist (1 + (t : ℂ)) 1) ^ n ≤ ε ^ n :=
        zpow_le_zpow_left₀ hn dist_nonneg hρlt.le
      have hup : ‖L (1 + (t : ℂ))‖ ≤ (2 * ‖g 1‖) * ε ^ n :=
        le_trans hb.le
          (mul_le_mul_of_nonneg_left hρpow (by linarith [hc]))
      exact ENNReal.ofReal_le_ofReal hup
    have hmeas : MeasurableSet (Set.Ioo (-ε) ε \ ({0} : Set ℝ)) :=
      measurableSet_Ioo.diff (measurableSet_singleton 0)
    calc MeasureTheory.lintegral
            (MeasureTheory.volume.restrict (Set.Ioo (-ε) ε \ {0}))
            (fun t : ℝ => ENNReal.ofReal ‖L (1 + (t : ℂ))‖)
        ≤ MeasureTheory.lintegral
            (MeasureTheory.volume.restrict (Set.Ioo (-ε) ε \ {0}))
            (fun _ : ℝ => ENNReal.ofReal ((2 * ‖g 1‖) * ε ^ n)) :=
          MeasureTheory.lintegral_mono_ae
            ((MeasureTheory.ae_restrict_mem hmeas).mono hpoint)
      _ = MeasureTheory.volume (Set.Ioo (-ε) ε \ {0}) *
            ENNReal.ofReal ((2 * ‖g 1‖) * ε ^ n) := by
          rw [MeasureTheory.lintegral_const,
            MeasureTheory.Measure.restrict_apply_univ, mul_comm]
      _ ≤ MeasureTheory.volume (Set.Ioo (-ε) ε) *
            ENNReal.ofReal ((2 * ‖g 1‖) * ε ^ n) := by
            gcongr
            exact Set.diff_subset
      _ = ENNReal.ofReal ((4 * ‖g 1‖) * (ε ^ n * ε)) := by
          rw [Real.volume_Ioo, ← ENNReal.ofReal_mul (by linarith [hεpos])]
          congr 1
          ring
  rcases lt_trichotomy n (Module.finrank ℤ E.toAffine.Point : ℤ) with hlt | heq | hgt
  · have hev := (hDiam n _ hMApos).1 hlt
    have hfalse : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), False := by
      filter_upwards [self_mem_nhdsWithin, hδev, hev] with ε hεpos hεδ hle
      have hεpos' : 0 < ε := hεpos
      have hYpos : 0 < ε ^ n * ε :=
        mul_pos (zpow_pos hεpos' n) hεpos'
      have hltE : ENNReal.ofReal ((‖g 1‖ / 16 *
            min ((1 / 2 : ℝ) ^ n) ((3 / 4 : ℝ) ^ n)) * (ε ^ n * ε)) <
          ENNReal.ofReal ((‖g 1‖ / 8 *
            min ((1 / 2 : ℝ) ^ n) ((3 / 4 : ℝ) ^ n)) * (ε ^ n * ε)) := by
        rw [ENNReal.ofReal_lt_ofReal_iff (mul_pos hCApos hYpos)]
        have heq2 : (‖g 1‖ / 16 * min ((1 / 2 : ℝ) ^ n) ((3 / 4 : ℝ) ^ n)) *
              (ε ^ n * ε) =
            ((‖g 1‖ / 8 * min ((1 / 2 : ℝ) ^ n) ((3 / 4 : ℝ) ^ n)) *
              (ε ^ n * ε)) / 2 := by ring
        rw [heq2]
        linarith [mul_pos hCApos hYpos]
      exact (not_le.mpr hltE) (le_trans (hA ε hεpos' hεδ) hle)
    obtain ⟨ε, hε⟩ := hfalse.exists
    exact hε.elim
  · rw [horder2, horder, heq]
    exact WithTop.coe_natCast _
  · have hev := (hDiam n _ hMBpos).2 hgt
    have hrank : 0 ≤ (Module.finrank ℤ E.toAffine.Point : ℤ) := by
      exact_mod_cast Nat.zero_le _
    have hfalse : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), False := by
      filter_upwards [self_mem_nhdsWithin, hδev, hev] with ε hεpos hεδ hle
      have hεpos' : 0 < ε := hεpos
      have hYpos : 0 < ε ^ n * ε :=
        mul_pos (zpow_pos hεpos' n) hεpos'
      have hltE : ENNReal.ofReal ((4 * ‖g 1‖) * (ε ^ n * ε)) <
          ENNReal.ofReal ((8 * ‖g 1‖) * (ε ^ n * ε)) := by
        rw [ENNReal.ofReal_lt_ofReal_iff (mul_pos hMBpos hYpos)]
        have heq2 : (8 * ‖g 1‖) * (ε ^ n * ε) =
            2 * ((4 * ‖g 1‖) * (ε ^ n * ε)) := by ring
        rw [heq2]
        linarith [mul_pos hCBpos hYpos]
      exact (not_le.mpr hltE)
        (le_trans hle (hB ε hεpos' hεδ (by omega)))
    obtain ⟨ε, hε⟩ := hfalse.exists
    exact hε.elim
