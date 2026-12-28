import Mathlib

theorem Conjectures.CenterManuscripts.RankWeakFromConnectedContourIntegral : (((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ s in nhdsWithin (1 : ℂ) {1}ᶜ, L s ≠ 0) ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → circleIntegral (fun s : ℂ => deriv L s / L s) 1 ε = (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (Module.finrank ℤ E.toAffine.Point : ℂ)) ∧ (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s)))) → ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point)) := by
  intro h E hE
  have clampContour : ∀ (B : ℂ → ℂ) (r : ℕ), MeromorphicAt B 1 →
      (∀ᶠ s in nhdsWithin (1 : ℂ) {1}ᶜ, B s ≠ 0) →
      (∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
        circleIntegral (fun s : ℂ => deriv B s / B s) 1 ε =
          (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (r : ℂ)) →
      meromorphicOrderAt B 1 = ((r : ℤ) : WithTop ℤ) := by
    intro B r hmB hne hcontour
    obtain ⟨δ, hδ, hcontour⟩ := hcontour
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
    have hgnear : ∀ᶠ s in nhds (1 : ℂ), AnalyticAt ℂ g s ∧ g s ≠ 0 := by
      filter_upwards [hgana.eventually_analyticAt,
        hgana.continuousAt.eventually_ne hg1] with s hs hsne
      exact ⟨hs, hsne⟩
    obtain ⟨η, hη, hηball⟩ := Metric.eventually_nhds_iff.mp hgnear
    set ρ : ℝ := min δ (min (a / 2) η) / 2 with hρdef
    have hminpos : 0 < min δ (min (a / 2) η) :=
      lt_min hδ (lt_min (half_pos ha) hη)
    have hρpos : 0 < ρ := by rw [hρdef]; linarith
    have hρδ : ρ < δ := by
      have h1 : min δ (min (a / 2) η) ≤ δ := min_le_left δ _
      rw [hρdef]; linarith
    have hρa : ρ < a / 2 := by
      have h1 : min δ (min (a / 2) η) ≤ a / 2 :=
        le_trans (min_le_right δ _) (min_le_left _ _)
      rw [hρdef]; linarith
    have hρη : ρ < η := by
      have h1 : min δ (min (a / 2) η) ≤ η :=
        le_trans (min_le_right δ _) (min_le_right _ _)
      rw [hρdef]; linarith
    have hident : ∀ s : ℂ, s ∈ Metric.sphere (1 : ℂ) ρ →
        deriv B s / B s =
          (s - 1)⁻¹ • ((n : ℂ) + (s - 1) * (deriv g s / g s)) := by
      intro s hs
      have hsdist : dist s (1 : ℂ) = ρ := Metric.mem_sphere.mp hs
      have hs1 : s ≠ 1 := by
        intro hseq
        rw [hseq, dist_self] at hsdist
        exact (ne_of_gt hρpos) hsdist.symm
      have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      have hg_s : AnalyticAt ℂ g s ∧ g s ≠ 0 :=
        hηball (by rw [hsdist]; exact hρη)
      have hdist : dist s (1 : ℂ) < a / 2 := by rw [hsdist]; exact hρa
      have hBs : B s = (s - 1) ^ n * g s := by
        have h1 := hball (lt_trans hdist (half_lt_self ha)) hs1
        simpa [smul_eq_mul] using h1
      have hlocal : B =ᶠ[nhds s] (fun t : ℂ => (t - 1) ^ n * g t) := by
        have hopen : ∀ᶠ t in nhds s, dist t (1 : ℂ) < a ∧ t ≠ 1 := by
          filter_upwards [Metric.ball_mem_nhds s
              (sub_pos.mpr (lt_trans hdist (half_lt_self ha))),
            isOpen_compl_singleton.mem_nhds hs1] with t ht ht1
          refine ⟨?_, ht1⟩
          have ht' : dist t s < a - dist s (1 : ℂ) := by
            simpa [Metric.mem_ball] using ht
          have htri := dist_triangle t s (1 : ℂ)
          linarith
        filter_upwards [hopen] with t ht
        have h1 := hball ht.1 ht.2
        simpa [smul_eq_mul] using h1
      have hpowDiff : DifferentiableAt ℂ (fun t : ℂ => (t - 1) ^ n) s :=
        (differentiableAt_id.sub_const (1 : ℂ)).zpow (Or.inl hs1')
      have hpowDeriv : deriv (fun t : ℂ => (t - 1) ^ n) s =
          (n : ℂ) * (s - 1) ^ (n - 1) := by
        have hcomp : deriv ((fun x : ℂ => x ^ n) ∘ (fun t : ℂ => t - 1)) s =
            (n : ℂ) * (s - 1) ^ (n - 1) := by
          have hsubDiff : DifferentiableAt ℂ (fun t : ℂ => t - 1) s :=
            differentiableAt_id.sub_const (1 : ℂ)
          rw [deriv_comp s (differentiableAt_zpow.mpr (Or.inl hs1')) hsubDiff]
          simp [deriv_zpow]
        exact hcomp
      have hderiv : deriv B s =
          (n : ℂ) * (s - 1) ^ (n - 1) * g s + (s - 1) ^ n * deriv g s := by
        rw [hlocal.deriv_eq]
        have hmul := deriv_mul hpowDiff hg_s.1.differentiableAt
        rw [hpowDeriv] at hmul
        exact hmul
      have hz : (s - 1) ^ n = (s - 1) * (s - 1) ^ (n - 1) := by
        have h3 := zpow_add₀ hs1' (1 : ℤ) (n - 1)
        simpa using h3
      have h34 : (s - 1) * (deriv B s / B s) =
          (n : ℂ) + (s - 1) * (deriv g s / g s) := by
        rw [hderiv, hBs, hz]
        field_simp [hs1', hg_s.2, zpow_ne_zero (n - 1) hs1']
      rw [smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hs1']
      exact h34
    have hφ : DifferentiableOn ℂ
        (fun s : ℂ => (n : ℂ) + (s - 1) * (deriv g s / g s))
        (Metric.closedBall (1 : ℂ) ρ) := by
      intro s hs
      have hsdist : dist s (1 : ℂ) ≤ ρ := Metric.mem_closedBall.mp hs
      have hg_s : AnalyticAt ℂ g s ∧ g s ≠ 0 :=
        hηball (lt_of_le_of_lt hsdist hρη)
      have hdiff : DifferentiableAt ℂ
          (fun t : ℂ => (n : ℂ) + (t - 1) * (deriv g t / g t)) s :=
        ((differentiableAt_id.sub_const (1 : ℂ)).mul
          (hg_s.1.deriv.differentiableAt.div
            hg_s.1.differentiableAt hg_s.2)).const_add (n : ℂ)
      exact hdiff.differentiableWithinAt
    have hIntN : circleIntegral (fun s : ℂ => deriv B s / B s) 1 ρ =
        (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (n : ℂ) := by
      rw [circleIntegral.integral_congr hρpos.le
        (fun s hs => hident s hs)]
      have hcauchy := hφ.circleIntegral_sub_inv_smul
        (w := (1 : ℂ)) (Metric.mem_ball_self hρpos)
      rw [hcauchy]
      simp [smul_eq_mul]
    have hIntR := hcontour ρ hρpos hρδ
    have hfact2 : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have hcast : (r : ℂ) = (n : ℂ) :=
      mul_left_cancel₀ hfact2 (hIntR.symm.trans hIntN)
    have hnr : n = (r : ℤ) := by
      have h2 : ((n : ℤ) : ℂ) = ((r : ℕ) : ℂ) := hcast.symm
      exact_mod_cast h2
    rw [hn', hnr]
  obtain ⟨h1, h2⟩ := h
  obtain ⟨L₁, U, hUopen, hUconn, h1U, hreach, hm₁, hag₁, hne₁,
    hcontour₁⟩ := h1 E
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
    clampContour L₁ (Module.finrank ℤ E.toAffine.Point) (hm₁ 1 h1U)
      hne₁ hcontour₁
  have hord₂ : meromorphicOrderAt L₂ 1 =
      ((Module.finrank ℤ E.toAffine.Point : ℤ) : WithTop ℤ) := by
    rw [← meromorphicOrderAt_congr hev1]
    exact hord₁
  refine ⟨L₂, ⟨hm₂, hag₂⟩, ?_⟩
  rw [hord₂]
  norm_cast
