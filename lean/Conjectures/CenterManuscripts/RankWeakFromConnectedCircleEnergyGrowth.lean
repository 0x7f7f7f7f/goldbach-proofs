import Mathlib

theorem Conjectures.CenterManuscripts.RankWeakFromConnectedCircleEnergyGrowth : (((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ s in nhdsWithin (1 : ℂ) {1}ᶜ, L s ≠ 0) ∧ Filter.Tendsto (fun ε : ℝ => Real.log ((∫ θ in (0 : ℝ)..(2 * Real.pi), ‖L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) / (2 * Real.pi)) / (2 * Real.log ε)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Module.finrank ℤ E.toAffine.Point : ℝ))) ∧ (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s)))) → ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point)) := by
  intro h E hE
  have clampEnergy : ∀ (B : ℂ → ℂ) (r : ℕ), MeromorphicAt B 1 →
      (∀ᶠ s in nhdsWithin (1 : ℂ) {1}ᶜ, B s ≠ 0) →
      Filter.Tendsto
        (fun ε : ℝ => Real.log ((∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖B (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) /
          (2 * Real.pi)) / (2 * Real.log ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (r : ℝ)) →
      meromorphicOrderAt B 1 = ((r : ℤ) : WithTop ℤ) := by
    intro B r hmB hne hlim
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
    have hKnn : 0 ≤ K := by
      rw [hKdef]
      positivity
    set bound : ℝ := min (a / 2) (min η (1 / 2)) with hbounddef
    have hboundpos : 0 < bound := by
      rw [hbounddef]
      exact lt_min (half_pos ha) (lt_min hη (by norm_num))
    have hbounda : bound ≤ a / 2 := by
      rw [hbounddef]
      exact min_le_left _ _
    have hboundη : bound ≤ η := by
      rw [hbounddef]
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hboundhalf : bound ≤ 1 / 2 := by
      rw [hbounddef]
      exact le_trans (min_le_right _ _) (min_le_right _ _)
    have hevbound : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ‖Real.log ((∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖B (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) /
            (2 * Real.pi)) / (2 * Real.log ε) - (n : ℝ)‖ ≤
          K * (-Real.log ε)⁻¹ := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hboundpos)]
        with ε hεpos hεbound
      have hεpos' : 0 < ε := hεpos
      have hεa : ε < a / 2 := lt_of_lt_of_le hεbound hbounda
      have hεη : ε < η := lt_of_lt_of_le hεbound hboundη
      have hεhalf : ε < 1 / 2 := lt_of_lt_of_le hεbound hboundhalf
      set pt : ℝ → ℂ := fun θ : ℝ =>
        1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) with hptdef
      have hptdist : ∀ θ : ℝ, dist (pt θ) (1 : ℂ) = ε := by
        intro θ
        have hexp : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by
          simp [Complex.norm_exp]
        rw [hptdef]
        simp only
        rw [dist_eq_norm]
        have hsub : (1 : ℂ) + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - 1 =
            (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by ring
        rw [hsub, norm_mul, hexp, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hεpos']
      have hptne : ∀ θ : ℝ, pt θ ≠ 1 := by
        intro θ hseq
        have hdist := hptdist θ
        rw [hseq, dist_self] at hdist
        exact (ne_of_gt hεpos') hdist.symm
      have hptnorm : ∀ θ : ℝ, ‖B (pt θ)‖ = ε ^ n * ‖g (pt θ)‖ := by
        intro θ
        have h1 := hnormB (pt θ) (by rw [hptdist θ]; linarith) (hptne θ)
        rw [h1]
        congr 1
        have h2 : ‖pt θ - 1‖ = ε := by
          rw [← hptdist θ, dist_eq_norm]
        rw [h2]
      have hcurve : Continuous pt := by
        rw [hptdef]
        fun_prop
      have hgcont : Continuous (fun θ : ℝ => g (pt θ)) := by
        rw [continuous_iff_continuousAt]
        intro θ
        have hana : AnalyticAt ℂ g (pt θ) :=
          (hηball (by rw [hptdist θ]; exact hεη)).1
        exact hana.continuousAt.comp hcurve.continuousAt
      have hzpowpos : 0 < ε ^ n := zpow_pos hεpos' n
      have hsqcont : Continuous
          (fun θ : ℝ => (ε ^ n * ‖g (pt θ)‖) ^ 2) :=
        (continuous_const.mul hgcont.norm).pow 2
      have hinteq : (∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖B (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (ε ^ n * ‖g (pt θ)‖) ^ 2 := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        have h1 : ‖B (pt θ)‖ ^ 2 = (ε ^ n * ‖g (pt θ)‖) ^ 2 := by
          rw [hptnorm θ]
        exact h1
      have hptbound : ∀ θ : ℝ,
          (ε ^ n * (c / 2)) ^ 2 ≤ (ε ^ n * ‖g (pt θ)‖) ^ 2 ∧
          (ε ^ n * ‖g (pt θ)‖) ^ 2 ≤ (ε ^ n * (3 * c / 2)) ^ 2 := by
        intro θ
        have hgn := hgnorm (pt θ) (by rw [hptdist θ]; exact hεη)
        have hlow : ε ^ n * (c / 2) ≤ ε ^ n * ‖g (pt θ)‖ :=
          mul_le_mul_of_nonneg_left (le_of_lt hgn.1) (le_of_lt hzpowpos)
        have hup : ε ^ n * ‖g (pt θ)‖ ≤ ε ^ n * (3 * c / 2) :=
          mul_le_mul_of_nonneg_left (le_of_lt hgn.2) (le_of_lt hzpowpos)
        constructor
        · exact pow_le_pow_left₀ (mul_nonneg (le_of_lt hzpowpos) (by linarith [hc])) hlow 2
        · exact pow_le_pow_left₀
            (mul_nonneg (le_of_lt hzpowpos) (norm_nonneg _)) hup 2
      have hpi : 0 < Real.pi := Real.pi_pos
      have htwopi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      have hintlower : 2 * Real.pi * (ε ^ n * (c / 2)) ^ 2 ≤
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (ε ^ n * ‖g (pt θ)‖) ^ 2 := by
        have h1 := intervalIntegral.integral_mono_on htwopi
          (intervalIntegrable_const (μ := MeasureTheory.volume)
            (c := (ε ^ n * (c / 2)) ^ 2))
          (hsqcont.intervalIntegrable 0 (2 * Real.pi))
          (fun θ hθ => (hptbound θ).1)
        have h2 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
            ((ε ^ n * (c / 2)) ^ 2)) =
            2 * Real.pi * (ε ^ n * (c / 2)) ^ 2 := by
          simp [intervalIntegral.integral_const]
        rw [h2] at h1
        exact h1
      have hintupper : (∫ θ in (0 : ℝ)..(2 * Real.pi),
            (ε ^ n * ‖g (pt θ)‖) ^ 2) ≤
          2 * Real.pi * (ε ^ n * (3 * c / 2)) ^ 2 := by
        have h1 := intervalIntegral.integral_mono_on htwopi
          (hsqcont.intervalIntegrable 0 (2 * Real.pi))
          (intervalIntegrable_const (μ := MeasureTheory.volume)
            (c := (ε ^ n * (3 * c / 2)) ^ 2))
          (fun θ hθ => (hptbound θ).2)
        have h2 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
            ((ε ^ n * (3 * c / 2)) ^ 2)) =
            2 * Real.pi * (ε ^ n * (3 * c / 2)) ^ 2 := by
          simp [intervalIntegral.integral_const]
        rw [h2] at h1
        exact h1
      rw [hinteq]
      set Iε : ℝ := (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (ε ^ n * ‖g (pt θ)‖) ^ 2) / (2 * Real.pi) with hIdef
      have hmeanlower : (ε ^ n * (c / 2)) ^ 2 ≤ Iε := by
        rw [hIdef, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
        have h1 : (ε ^ n * (c / 2)) ^ 2 * (2 * Real.pi) =
            2 * Real.pi * (ε ^ n * (c / 2)) ^ 2 := by ring
        rw [h1]
        exact hintlower
      have hmeanupper : Iε ≤ (ε ^ n * (3 * c / 2)) ^ 2 := by
        rw [hIdef, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
        have h1 : (ε ^ n * (3 * c / 2)) ^ 2 * (2 * Real.pi) =
            2 * Real.pi * (ε ^ n * (3 * c / 2)) ^ 2 := by ring
        rw [h1]
        exact hintupper
      have hmeanpos : 0 < Iε :=
        lt_of_lt_of_le (pow_pos (mul_pos hzpowpos (half_pos hc)) 2) hmeanlower
      have hloglower : 2 * ((n : ℝ) * Real.log ε + Real.log (c / 2)) ≤
          Real.log Iε := by
        have h1 : Real.log ((ε ^ n * (c / 2)) ^ 2) ≤ Real.log Iε :=
          Real.log_le_log (pow_pos (mul_pos hzpowpos (half_pos hc)) 2) hmeanlower
        have h2 : Real.log ((ε ^ n * (c / 2)) ^ 2) =
            2 * ((n : ℝ) * Real.log ε + Real.log (c / 2)) := by
          rw [Real.log_pow, Real.log_mul (ne_of_gt hzpowpos)
            (ne_of_gt (half_pos hc)), Real.log_zpow]
          push_cast
          ring
        rw [h2] at h1
        exact h1
      have hlogupper : Real.log Iε ≤
          2 * ((n : ℝ) * Real.log ε + Real.log (3 * c / 2)) := by
        have h1 : Real.log Iε ≤ Real.log ((ε ^ n * (3 * c / 2)) ^ 2) :=
          Real.log_le_log hmeanpos hmeanupper
        have h2 : Real.log ((ε ^ n * (3 * c / 2)) ^ 2) =
            2 * ((n : ℝ) * Real.log ε + Real.log (3 * c / 2)) := by
          rw [Real.log_pow, Real.log_mul (ne_of_gt hzpowpos)
            (ne_of_gt (by linarith [hc] : (0 : ℝ) < 3 * c / 2)), Real.log_zpow]
          push_cast
          ring
        rw [h2] at h1
        exact h1
      have hnum : |Real.log Iε - 2 * ((n : ℝ) * Real.log ε)| ≤ 2 * K := by
        have hlowK : -K ≤ Real.log (c / 2) := by
          rw [hKdef]
          have h2 := neg_abs_le (Real.log (c / 2))
          have h3 := abs_nonneg (Real.log (3 * c / 2))
          linarith
        have hupK : Real.log (3 * c / 2) ≤ K := by
          rw [hKdef]
          have h2 := le_abs_self (Real.log (3 * c / 2))
          have h3 := abs_nonneg (Real.log (c / 2))
          linarith
        rw [abs_le]
        constructor <;> linarith [hloglower, hlogupper, hlowK, hupK]
      have hlogneg : Real.log ε < 0 :=
        Real.log_neg hεpos' (by linarith)
      have hlogne : Real.log ε ≠ 0 := ne_of_lt hlogneg
      have hdiff : Real.log Iε / (2 * Real.log ε) - (n : ℝ) =
          (Real.log Iε - 2 * ((n : ℝ) * Real.log ε)) /
            (2 * Real.log ε) := by
        have hdenne : (2 : ℝ) * Real.log ε ≠ 0 :=
          mul_ne_zero (by norm_num) hlogne
        field_simp
      have hdenpos : (0 : ℝ) < 2 * (-Real.log ε) :=
        mul_pos (by norm_num) (by linarith)
      have hdiv : |Real.log Iε - 2 * ((n : ℝ) * Real.log ε)| /
            (2 * (-Real.log ε)) ≤ K * (-Real.log ε)⁻¹ := by
        rw [div_le_iff₀ hdenpos]
        have heq : K * (-Real.log ε)⁻¹ * (2 * (-Real.log ε)) = 2 * K := by
          field_simp
        rw [heq]
        exact hnum
      have hgoal : ‖Real.log Iε / (2 * Real.log ε) - (n : ℝ)‖ ≤
          K * (-Real.log ε)⁻¹ := by
        rw [hdiff, norm_div, Real.norm_eq_abs, Real.norm_eq_abs]
        have habsden : |2 * Real.log ε| = 2 * (-Real.log ε) := by
          have h1 : 2 * Real.log ε < 0 :=
            mul_neg_of_pos_of_neg (by norm_num) hlogneg
          rw [abs_of_neg h1]
          ring
        rw [habsden]
        exact hdiv
      exact hgoal
    have hlimzero : Filter.Tendsto
        (fun ε : ℝ => Real.log ((∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖B (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) /
            (2 * Real.pi)) / (2 * Real.log ε) - (n : ℝ))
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
        (fun ε : ℝ => Real.log ((∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖B (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) /
            (2 * Real.pi)) / (2 * Real.log ε))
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
    henergy₁⟩ := h1 E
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
    clampEnergy L₁ (Module.finrank ℤ E.toAffine.Point) (hm₁ 1 h1U)
      hne₁ henergy₁
  have hord₂ : meromorphicOrderAt L₂ 1 =
      ((Module.finrank ℤ E.toAffine.Point : ℤ) : WithTop ℤ) := by
    rw [← meromorphicOrderAt_congr hev1]
    exact hord₁
  refine ⟨L₂, ⟨hm₂, hag₂⟩, ?_⟩
  rw [hord₂]
  norm_cast
