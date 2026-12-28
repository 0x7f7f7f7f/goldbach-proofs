import Mathlib

theorem Conjectures.CenterManuscripts.RankWeakFromConnectedCircleMaximumGrowth : (((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ s in nhdsWithin (1 : ℂ) {1}ᶜ, L s ≠ 0) ∧ ∃ M : ℝ → ℝ, ∃ δ : ℝ, 0 < δ ∧ (∀ ε : ℝ, 0 < ε → ε < δ → (∃ s : ℂ, dist s (1 : ℂ) = ε ∧ M ε = ‖L s‖) ∧ ∀ s : ℂ, dist s (1 : ℂ) = ε → ‖L s‖ ≤ M ε) ∧ Filter.Tendsto (fun ε : ℝ => Real.log (M ε) / Real.log ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Module.finrank ℤ E.toAffine.Point : ℝ))) ∧ (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s)))) → ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point)) := by
  intro h E hE
  have clampMaximum : ∀ (B : ℂ → ℂ) (r : ℕ), MeromorphicAt B 1 →
      (∀ᶠ s in nhdsWithin (1 : ℂ) {1}ᶜ, B s ≠ 0) →
      (∃ M : ℝ → ℝ, ∃ δ : ℝ, 0 < δ ∧
        (∀ ε : ℝ, 0 < ε → ε < δ →
          (∃ s : ℂ, dist s (1 : ℂ) = ε ∧ M ε = ‖B s‖) ∧
          ∀ s : ℂ, dist s (1 : ℂ) = ε → ‖B s‖ ≤ M ε) ∧
        Filter.Tendsto (fun ε : ℝ => Real.log (M ε) / Real.log ε)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (r : ℝ))) →
      meromorphicOrderAt B 1 = ((r : ℤ) : WithTop ℤ) := by
    intro B r hmB hne hmaxdata
    obtain ⟨M, δ, hδ, hmax, hlim⟩ := hmaxdata
    have htop : meromorphicOrderAt B 1 ≠ ⊤ := by
      intro htop
      have hzero : B =ᶠ[nhdsWithin (1 : ℂ) {1}ᶜ] 0 :=
        meromorphicOrderAt_eq_top_iff.mp htop
      obtain ⟨s, hs, hsne⟩ := (hzero.and hne).exists
      exact hsne (by simpa using hs)
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
    have hn' : meromorphicOrderAt B 1 = ((n : ℤ) : WithTop ℤ) := hn.symm
    obtain ⟨g, hgana, hg1, hfact⟩ := by
      first
        | exact (meromorphicOrderAt_eq_int_iff hmB).mp hn'
        | exact meromorphicOrderAt_eq_int_iff.mp hn'
        | exact (MeromorphicAt.meromorphicOrderAt_eq_int_iff hmB).mp hn'
    obtain ⟨a, ha, hball⟩ :=
      Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hfact)
    set c : ℝ := ‖g 1‖ with hcdef
    have hc : 0 < c := by
      rw [hcdef]
      exact norm_pos_iff.mpr hg1
    have hgnear : ∀ᶠ s in nhds (1 : ℂ),
        AnalyticAt ℂ g s ∧ g s ≠ 0 ∧ dist ‖g s‖ c < c / 2 := by
      have hcont : ContinuousAt (fun s : ℂ => ‖g s‖) 1 :=
        hgana.continuousAt.norm
      have hev : ∀ᶠ s in nhds (1 : ℂ), dist ‖g s‖ c < c / 2 := by
        have hmem := hcont.eventually
          (Metric.ball_mem_nhds c (half_pos hc))
        filter_upwards [hmem] with s hs
        simpa [Metric.mem_ball, hcdef] using hs
      filter_upwards [hgana.eventually_analyticAt,
        hgana.continuousAt.eventually_ne hg1, hev] with s hs hsne hsdist
      exact ⟨hs, hsne, hsdist⟩
    obtain ⟨η, hη, hηball⟩ := Metric.eventually_nhds_iff.mp hgnear
    have hgnorm : ∀ s : ℂ, dist s (1 : ℂ) < η →
        c / 2 < ‖g s‖ ∧ ‖g s‖ < 3 * c / 2 := by
      intro s hs
      have hdist : dist ‖g s‖ c < c / 2 := (hηball hs).2.2
      rw [Real.dist_eq] at hdist
      have habs := abs_lt.mp hdist
      constructor <;> linarith
    have hnormB : ∀ s : ℂ, dist s (1 : ℂ) < a → s ≠ 1 →
        ‖B s‖ = ‖s - 1‖ ^ n * ‖g s‖ := by
      intro s hs hs1
      have h1 := hball hs hs1
      have hBs : B s = (s - 1) ^ n * g s := by
        simpa [smul_eq_mul] using h1
      rw [hBs, norm_mul, norm_zpow]
    set K : ℝ := |Real.log (c / 2)| + |Real.log (3 * c / 2)| with hKdef
    set bound : ℝ := min δ (min (a / 2) (min η (1 / 2))) with hbounddef
    have hboundpos : 0 < bound := by
      rw [hbounddef]
      exact lt_min hδ (lt_min (half_pos ha) (lt_min hη (by norm_num)))
    have hboundδ : bound ≤ δ := by
      rw [hbounddef]
      exact min_le_left δ _
    have hbounda : bound ≤ a / 2 := by
      rw [hbounddef]
      exact le_trans (min_le_right δ _) (min_le_left _ _)
    have hboundη : bound ≤ η := by
      rw [hbounddef]
      exact le_trans (min_le_right δ _)
        (le_trans (min_le_right _ _) (min_le_left _ _))
    have hboundhalf : bound ≤ 1 / 2 := by
      rw [hbounddef]
      exact le_trans (min_le_right δ _)
        (le_trans (min_le_right _ _) (min_le_right _ _))
    have hevbound : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ‖Real.log (M ε) / Real.log ε - (n : ℝ)‖ ≤
          K * (-Real.log ε)⁻¹ := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hboundpos)]
        with ε hεpos hεbound
      have hεpos' : 0 < ε := hεpos
      have hεδ : ε < δ := lt_of_lt_of_le hεbound hboundδ
      have hεa : ε < a / 2 := lt_of_lt_of_le hεbound hbounda
      have hεη : ε < η := lt_of_lt_of_le hεbound hboundη
      have hεhalf : ε < 1 / 2 := lt_of_lt_of_le hεbound hboundhalf
      obtain ⟨⟨sstar, hsdist, hsM⟩, hupper⟩ := hmax ε hεpos' hεδ
      have hsstar1 : ‖sstar - 1‖ = ε := by
        rw [← hsdist, dist_eq_norm]
      have hsstarne : sstar ≠ 1 := by
        intro hseq
        rw [hseq, dist_self] at hsdist
        exact (ne_of_gt hεpos') hsdist.symm
      have hMupper : M ε ≤ ε ^ n * (3 * c / 2) := by
        have h1 : M ε = ε ^ n * ‖g sstar‖ := by
          rw [hsM, hnormB sstar (by rw [hsdist]; linarith) hsstarne,
            hsstar1]
        rw [h1]
        exact mul_le_mul_of_nonneg_left
          (le_of_lt (hgnorm sstar (by rw [hsdist]; exact hεη)).2)
          (zpow_nonneg hεpos'.le n)
      have hpdist : dist (1 + (ε : ℂ)) (1 : ℂ) = ε := by
        simp [dist_eq_norm, abs_of_pos hεpos']
      have hpne : (1 : ℂ) + (ε : ℂ) ≠ 1 := by
        simp [ne_of_gt hεpos']
      have hMlower : ε ^ n * (c / 2) ≤ M ε := by
        have h1 : ‖B (1 + (ε : ℂ))‖ =
            ε ^ n * ‖g (1 + (ε : ℂ))‖ := by
          rw [hnormB (1 + (ε : ℂ)) (by rw [hpdist]; linarith) hpne]
          congr 1
          simp [abs_of_pos hεpos']
        have h2 : ε ^ n * (c / 2) ≤ ‖B (1 + (ε : ℂ))‖ := by
          rw [h1]
          exact mul_le_mul_of_nonneg_left
            (le_of_lt (hgnorm (1 + (ε : ℂ))
              (by rw [hpdist]; exact hεη)).1)
            (zpow_nonneg hεpos'.le n)
        exact le_trans h2 (hupper (1 + (ε : ℂ)) hpdist)
      have hzpowpos : 0 < ε ^ n := zpow_pos hεpos' n
      have hlowpos : 0 < ε ^ n * (c / 2) :=
        mul_pos hzpowpos (half_pos hc)
      have hMpos : 0 < M ε := lt_of_lt_of_le hlowpos hMlower
      have hloglower : (n : ℝ) * Real.log ε + Real.log (c / 2) ≤
          Real.log (M ε) := by
        have h1 := Real.log_le_log hlowpos hMlower
        rw [Real.log_mul (ne_of_gt hzpowpos)
          (ne_of_gt (half_pos hc)), Real.log_zpow] at h1
        exact h1
      have hlogupper : Real.log (M ε) ≤
          (n : ℝ) * Real.log ε + Real.log (3 * c / 2) := by
        have h1 := Real.log_le_log hMpos hMupper
        rw [Real.log_mul (ne_of_gt hzpowpos)
          (show (3 * c / 2 : ℝ) ≠ 0 by positivity), Real.log_zpow] at h1
        exact h1
      have hnum : |Real.log (M ε) - (n : ℝ) * Real.log ε| ≤ K := by
        rw [abs_le]
        constructor <;> linarith [neg_abs_le (Real.log (c / 2)),
          le_abs_self (Real.log (3 * c / 2)),
          abs_nonneg (Real.log (c / 2)),
          abs_nonneg (Real.log (3 * c / 2))]
      have hlogneg : Real.log ε < 0 :=
        Real.log_neg hεpos' (by linarith)
      have hlogne : Real.log ε ≠ 0 := ne_of_lt hlogneg
      have hdiff : Real.log (M ε) / Real.log ε - (n : ℝ) =
          (Real.log (M ε) - (n : ℝ) * Real.log ε) / Real.log ε := by
        rw [eq_div_iff hlogne, sub_mul, div_mul_cancel₀ _ hlogne]
      have hdiv : |Real.log (M ε) - (n : ℝ) * Real.log ε| /
            (-Real.log ε) ≤ K * (-Real.log ε)⁻¹ := by
        have hpos : (0 : ℝ) < -Real.log ε := by linarith
        rw [← div_eq_mul_inv, div_le_iff₀ hpos,
          div_mul_cancel₀ _ (ne_of_gt hpos)]
        exact hnum
      rw [hdiff, norm_div, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_neg hlogneg]
      exact hdiv
    have hlimzero : Filter.Tendsto
        (fun ε : ℝ => Real.log (M ε) / Real.log ε - (n : ℝ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      apply squeeze_zero_norm' hevbound
      have hneg : Filter.Tendsto (fun ε : ℝ => -Real.log ε)
          (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
        by
          first
            | exact Real.tendsto_log_nhdsGT_zero.neg_atBot
            | exact Filter.tendsto_neg_atBot_atTop.comp
                Real.tendsto_log_nhdsGT_zero
      have hinv := (tendsto_inv_atTop_zero.comp hneg).const_mul K
      simpa using hinv
    have hlimn : Filter.Tendsto
        (fun ε : ℝ => Real.log (M ε) / Real.log ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (n : ℝ)) := by
      simpa using hlimzero.const_add (n : ℝ)
    have hrn : (r : ℝ) = (n : ℝ) :=
      tendsto_nhds_unique hlim hlimn
    have hnr : n = (r : ℤ) := by
      have h2 : ((n : ℤ) : ℝ) = ((r : ℕ) : ℝ) := hrn.symm
      exact_mod_cast h2
    rw [hn', hnr]
  obtain ⟨h1, h2⟩ := h
  obtain ⟨L₁, U, hUopen, hUconn, h1U, hreach, hm₁, hag₁, hne₁,
    hmax₁⟩ := h1 E
  obtain ⟨L₂, hm₂, hag₂⟩ := h2 E
  obtain ⟨s0, hs0U, hs0re⟩ := hreach
  have hsub : MeromorphicOn (L₁ - L₂) U :=
    fun x hx => (hm₁ x hx).sub (hm₂ x)
  have hev0 : (L₁ - L₂) =ᶠ[nhdsWithin s0 {s0}ᶜ] 0 := by
    have hopen : IsOpen {s : ℂ | 3 / 2 < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((hUopen.inter hopen).mem_nhds ⟨hs0U, hs0re⟩)] with s hs
    simp [hag₁ s hs.1 hs.2, hag₂ s hs.2]
  have htop0 : meromorphicOrderAt (L₁ - L₂) s0 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    exact hev0
  have htop1 : meromorphicOrderAt (L₁ - L₂) 1 = ⊤ :=
    hsub.meromorphicOrderAt_eq_top_of_isPreconnected
      hUconn.isPreconnected hs0U h1U htop0
  have hev1 : L₁ =ᶠ[nhdsWithin (1 : ℂ) {1}ᶜ] L₂ := by
    have htop := meromorphicOrderAt_eq_top_iff.mp htop1
    filter_upwards [htop] with s hs
    exact sub_eq_zero.mp (by simpa using hs)
  have hord₁ : meromorphicOrderAt L₁ 1 =
      ((Module.finrank ℤ E.toAffine.Point : ℤ) : WithTop ℤ) :=
    clampMaximum L₁ (Module.finrank ℤ E.toAffine.Point) (hm₁ 1 h1U)
      hne₁ hmax₁
  have hord₂ : meromorphicOrderAt L₂ 1 =
      ((Module.finrank ℤ E.toAffine.Point : ℤ) : WithTop ℤ) := by
    rw [← meromorphicOrderAt_congr hev1]
    exact hord₁
  refine ⟨L₂, ⟨hm₂, hag₂⟩, ?_⟩
  rw [hord₂]
  norm_cast
