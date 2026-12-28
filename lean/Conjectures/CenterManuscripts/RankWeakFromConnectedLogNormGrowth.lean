import Mathlib

theorem Conjectures.CenterManuscripts.RankWeakFromConnectedLogNormGrowth : (((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ s in nhdsWithin (1 : ℂ) {1}ᶜ, L s ≠ 0) ∧ Filter.Tendsto (fun s : ℂ => Real.log ‖L s‖ / Real.log ‖s - 1‖) (nhdsWithin (1 : ℂ) {1}ᶜ) (nhds (Module.finrank ℤ E.toAffine.Point : ℝ))) ∧ (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s)))) → ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point)) := by
  intro h E hE
  have clampGrowth : ∀ (B : ℂ → ℂ) (r : ℕ), MeromorphicAt B 1 →
      (∀ᶠ s in nhdsWithin (1 : ℂ) {1}ᶜ, B s ≠ 0) →
      Filter.Tendsto (fun s : ℂ => Real.log ‖B s‖ / Real.log ‖s - 1‖)
        (nhdsWithin (1 : ℂ) {1}ᶜ) (nhds (r : ℝ)) →
      meromorphicOrderAt B 1 = ((r : ℤ) : WithTop ℤ) := by
    intro B r hmB hne hgrowth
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
    obtain ⟨ε, hε, hball⟩ :=
      Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hfact)
    have heq : (fun s : ℂ => Real.log ‖B s‖ / Real.log ‖s - 1‖)
        =ᶠ[nhdsWithin (1 : ℂ) {1}ᶜ]
        (fun s : ℂ => (n : ℝ) + Real.log ‖g s‖ / Real.log ‖s - 1‖) := by
      have hgnear : ∀ᶠ s in nhds (1 : ℂ), AnalyticAt ℂ g s ∧ g s ≠ 0 := by
        filter_upwards [hgana.eventually_analyticAt,
          hgana.continuousAt.eventually_ne hg1] with s hs hsne
        exact ⟨hs, hsne⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (1 : ℂ) (half_pos hε)),
        mem_nhdsWithin_of_mem_nhds hgnear, self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (1 : ℂ)
          (show (0 : ℝ) < 1 / 2 by norm_num))] with s hsdist hg_s hsne hsdist2
      have hs1 : s ≠ 1 := by simpa using hsne
      have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      have hdist : dist s (1 : ℂ) < ε / 2 := by
        simpa [Metric.mem_ball] using hsdist
      have hBs : B s = (s - 1) ^ n * g s := by
        have h1 := hball (lt_trans hdist (half_lt_self hε)) hs1
        simpa [smul_eq_mul] using h1
      have hnormpos : 0 < ‖s - 1‖ := norm_pos_iff.mpr hs1'
      have hnormlt : ‖s - 1‖ < 1 / 2 := by
        have h2 : dist s (1 : ℂ) < 1 / 2 := by
          simpa [Metric.mem_ball] using hsdist2
        rwa [dist_eq_norm] at h2
      have hlogne : Real.log ‖s - 1‖ ≠ 0 :=
        ne_of_lt (Real.log_neg hnormpos (lt_trans hnormlt (by norm_num)))
      have hnormB : ‖B s‖ = ‖s - 1‖ ^ n * ‖g s‖ := by
        rw [hBs, norm_mul, norm_zpow]
      have hlogB : Real.log ‖B s‖ =
          (n : ℝ) * Real.log ‖s - 1‖ + Real.log ‖g s‖ := by
        rw [hnormB, Real.log_mul (zpow_pos hnormpos n).ne'
          (norm_ne_zero_iff.mpr hg_s.2), Real.log_zpow]
      rw [hlogB]
      field_simp [hlogne]
    have hlogg : Filter.Tendsto (fun s : ℂ => Real.log ‖g s‖)
        (nhdsWithin (1 : ℂ) {1}ᶜ) (nhds (Real.log ‖g 1‖)) := by
      have hcont : ContinuousAt (fun s : ℂ => Real.log ‖g s‖) 1 :=
        hgana.continuousAt.norm.log (norm_ne_zero_iff.mpr hg1)
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hden : Filter.Tendsto (fun s : ℂ => Real.log ‖s - 1‖)
        (nhdsWithin (1 : ℂ) {1}ᶜ) Filter.atBot := by
      have hnormWithin : Filter.Tendsto (fun s : ℂ => ‖s - 1‖)
          (nhdsWithin (1 : ℂ) {1}ᶜ) (nhdsWithin 0 (Set.Ioi 0)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hcont : ContinuousAt (fun s : ℂ => ‖s - 1‖) 1 := by fun_prop
          simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs
          have hs1 : s ≠ 1 := by simpa using hs
          exact norm_pos_iff.mpr (sub_ne_zero.mpr hs1)
      exact Real.tendsto_log_nhdsGT_zero.comp hnormWithin
    have hratio0 : Filter.Tendsto
        (fun s : ℂ => Real.log ‖g s‖ / Real.log ‖s - 1‖)
        (nhdsWithin (1 : ℂ) {1}ᶜ) (nhds 0) :=
      hlogg.div_atBot hden
    have hlimn : Filter.Tendsto
        (fun s : ℂ => Real.log ‖B s‖ / Real.log ‖s - 1‖)
        (nhdsWithin (1 : ℂ) {1}ᶜ) (nhds (n : ℝ)) := by
      have hsum : Filter.Tendsto
          (fun s : ℂ => (n : ℝ) + Real.log ‖g s‖ / Real.log ‖s - 1‖)
          (nhdsWithin (1 : ℂ) {1}ᶜ) (nhds ((n : ℝ) + 0)) :=
        tendsto_const_nhds.add hratio0
      simp at hsum
      exact Filter.Tendsto.congr' heq.symm hsum
    have hnr : n = (r : ℤ) := by
      have hcast : (n : ℝ) = (r : ℝ) := tendsto_nhds_unique hlimn hgrowth
      exact_mod_cast hcast
    rw [hn', hnr]
  obtain ⟨h1, h2⟩ := h
  obtain ⟨L₁, U, hUopen, hUconn, h1U, hreach, hm₁, hag₁, hne₁, hgrowth⟩ := h1 E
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
    clampGrowth L₁ (Module.finrank ℤ E.toAffine.Point) (hm₁ 1 h1U) hne₁ hgrowth
  have hord₂ : meromorphicOrderAt L₂ 1 =
      ((Module.finrank ℤ E.toAffine.Point : ℤ) : WithTop ℤ) := by
    rw [← meromorphicOrderAt_congr hev1]
    exact hord₁
  refine ⟨L₂, ⟨hm₂, hag₂⟩, ?_⟩
  rw [hord₂]
  norm_cast
