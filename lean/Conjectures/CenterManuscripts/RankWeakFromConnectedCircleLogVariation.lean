import Mathlib

theorem Conjectures.CenterManuscripts.RankWeakFromConnectedCircleLogVariation : (((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ w : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L w ≠ 0) ∧ AnalyticAt ℂ L 1 ∧ (∀ k : ℤ, (k < (Module.finrank ℤ E.toAffine.Point : ℤ) → ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ((k : ℝ) + 1 / 2) * (2 * Real.pi) ≤ ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), ‖((ε : ℂ) * Complex.exp (θ * Complex.I)) * deriv L (1 + (ε : ℂ) * Complex.exp (θ * Complex.I)) / L (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖) ∧ ((Module.finrank ℤ E.toAffine.Point : ℤ) < k → ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), ‖((ε : ℂ) * Complex.exp (θ * Complex.I)) * deriv L (1 + (ε : ℂ) * Complex.exp (θ * Complex.I)) / L (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖) ≤ ((k : ℝ) - 1 / 2) * (2 * Real.pi))) ∧ ∃ L' : ℂ → ℂ, Meromorphic L' ∧ ∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) → ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point)) := by
  intro h E hE
  have clampLogDeriv : ∀ (B : ℂ → ℂ) (r : ℕ), MeromorphicAt B 1 →
      (∀ᶠ s in nhdsWithin (1 : ℂ) {1}ᶜ, B s ≠ 0) →
      AnalyticAt ℂ B 1 → (∀ k : ℤ, (k < (r : ℤ) → ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ((k : ℝ) + 1 / 2) * (2 * Real.pi) ≤ ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), ‖((ε : ℂ) * Complex.exp (θ * Complex.I)) * deriv B (1 + (ε : ℂ) * Complex.exp (θ * Complex.I)) / B (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖) ∧ ((r : ℤ) < k → ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), ‖((ε : ℂ) * Complex.exp (θ * Complex.I)) * deriv B (1 + (ε : ℂ) * Complex.exp (θ * Complex.I)) / B (1 + (ε : ℂ) * Complex.exp (θ * Complex.I))‖) ≤ ((k : ℝ) - 1 / 2) * (2 * Real.pi))) →
      meromorphicOrderAt B 1 = ((r : ℤ) : WithTop ℤ) := by
    intro B r hmB hne hB hlim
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
    have heq : (fun s : ℂ => (s - 1) * (deriv B s / B s)) =ᶠ[nhdsWithin (1 : ℂ) {1}ᶜ]
        (fun s : ℂ => (n : ℂ) + (s - 1) * (deriv g s / g s)) := by
      have hgnear : ∀ᶠ s in nhds (1 : ℂ), AnalyticAt ℂ g s ∧ g s ≠ 0 := by
        filter_upwards [hgana.eventually_analyticAt,
          hgana.continuousAt.eventually_ne hg1] with s hs hsne
        exact ⟨hs, hsne⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (1 : ℂ) (half_pos hε)),
        mem_nhdsWithin_of_mem_nhds hgnear, self_mem_nhdsWithin] with s hsdist hg_s hsne
      have hs1 : s ≠ 1 := by simpa using hsne
      have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      have hdist : dist s (1 : ℂ) < ε / 2 := by
        simpa [Metric.mem_ball] using hsdist
      have hBs : B s = (s - 1) ^ n * g s := by
        have h1 := hball (lt_trans hdist (half_lt_self hε)) hs1
        simpa [smul_eq_mul] using h1
      have hlocal : B =ᶠ[nhds s] (fun t : ℂ => (t - 1) ^ n * g t) := by
        have hopen : ∀ᶠ t in nhds s, dist t (1 : ℂ) < ε ∧ t ≠ 1 := by
          filter_upwards [Metric.ball_mem_nhds s (sub_pos.mpr (lt_trans hdist (half_lt_self hε))),
            isOpen_compl_singleton.mem_nhds hs1] with t ht ht1
          refine ⟨?_, ht1⟩
          have ht' : dist t s < ε - dist s (1 : ℂ) := by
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
      rw [hderiv, hBs, hz]
      field_simp [hs1', hg_s.2, zpow_ne_zero (n - 1) hs1']
    have hglim : Filter.Tendsto (fun s : ℂ => deriv g s / g s)
        (nhdsWithin (1 : ℂ) {1}ᶜ) (nhds (deriv g 1 / g 1)) := by
      have hcont : ContinuousAt (fun s : ℂ => deriv g s / g s) 1 :=
        hgana.deriv.continuousAt.div hgana.continuousAt hg1
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hsublim : Filter.Tendsto (fun s : ℂ => s - 1)
        (nhdsWithin (1 : ℂ) {1}ᶜ) (nhds 0) := by
      have hcont : ContinuousAt (fun s : ℂ => s - 1) (1 : ℂ) := by fun_prop
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hlimn : Filter.Tendsto (fun s : ℂ => (s - 1) * (deriv B s / B s))
        (nhdsWithin (1 : ℂ) {1}ᶜ) (nhds (n : ℂ)) := by
      have hsum : Filter.Tendsto
          (fun s : ℂ => (n : ℂ) + (s - 1) * (deriv g s / g s))
          (nhdsWithin (1 : ℂ) {1}ᶜ) (nhds ((n : ℂ) + 0 * (deriv g 1 / g 1))) :=
        tendsto_const_nhds.add (hsublim.mul hglim)
      simp at hsum
      exact Filter.Tendsto.congr' heq.symm hsum
    have hn0 : 0 ≤ n := by
      have hh := hB.meromorphicOrderAt_nonneg
      rw [hn'] at hh
      exact_mod_cast hh
    have hlimr := hlimn.norm
    rw [Complex.norm_intCast, abs_of_nonneg (show (0 : ℝ) ≤ n by exact_mod_cast hn0)] at hlimr
    have hevent := (Metric.tendsto_nhds.mp hlimr (1/4) (by norm_num)).and
      (hne.and (hB.eventually_analyticAt.filter_mono nhdsWithin_le_nhds))
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hevent)
    let f : ℝ → ℝ → ℝ := fun x t => ‖((x : ℂ) * Complex.exp (t * Complex.I)) *
      deriv B (1 + (x : ℂ) * Complex.exp (t * Complex.I)) / B (1 + (x : ℂ) * Complex.exp (t * Complex.I))‖
    have hpos : 0 < 2 * Real.pi := by positivity
    have hbound : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ((n : ℝ) - 1/4) * (2 * Real.pi) ≤ (∫ t in (0 : ℝ)..(2 * Real.pi), f x t) ∧
        (∫ t in (0 : ℝ)..(2 * Real.pi), f x t) ≤ ((n : ℝ) + 1/4) * (2 * Real.pi) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with x hx hxd
      change 0 < x at hx
      change x < δ at hxd
      let z : ℝ → ℂ := fun t => (x : ℂ) * Complex.exp (t * Complex.I)
      have hz : Continuous z := by unfold z; fun_prop
      have hpt : ∀ t, ((n : ℝ) - 1/4 ≤ f x t ∧ f x t ≤ (n : ℝ) + 1/4) ∧
          B (1 + z t) ≠ 0 ∧ AnalyticAt ℂ B (1 + z t) := by
        intro t
        have hd : dist (1 + z t) 1 = x := by
          rw [dist_eq_norm, add_sub_cancel_left]
          simp [z, norm_mul, Complex.norm_exp, abs_of_pos hx]
        have hne1 : 1 + z t ≠ 1 := dist_pos.mp (hd.symm ▸ hx : 0 < dist (1 + z t) 1)
        obtain ⟨hh, h1, h2⟩ := hb (show dist (1 + z t) 1 < δ by rw [hd]; exact hxd) hne1
        refine ⟨?_, h1, h2⟩
        change dist ‖(1 + z t - 1) * (deriv B (1 + z t) / B (1 + z t))‖ (n : ℝ) < 1/4 at hh
        rw [add_sub_cancel_left, ← mul_div_assoc, Real.dist_eq, abs_lt] at hh
        change (n : ℝ) - 1/4 ≤ ‖z t * deriv B (1 + z t) / B (1 + z t)‖ ∧
          ‖z t * deriv B (1 + z t) / B (1 + z t)‖ ≤ (n : ℝ) + 1/4
        constructor <;> linarith
      have hct : Continuous (f x) := by
        apply continuous_iff_continuousAt.mpr
        intro t
        have hp := (hpt t).2
        have hc : ContinuousAt (fun u => 1 + z u) t := continuousAt_const.add hz.continuousAt
        exact ((hz.continuousAt.mul (hp.2.deriv.continuousAt.comp (f := fun u => 1 + z u) hc)).div
          (hp.2.continuousAt.comp (f := fun u => 1 + z u) hc) hp.1).norm
      have hint := hct.intervalIntegrable 0 (2 * Real.pi) (μ := MeasureTheory.volume)
      constructor
      · have hi := intervalIntegral.integral_mono_on hpos.le intervalIntegrable_const hint
          (fun t _ => (hpt t).1.1)
        simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using hi
      · have hi := intervalIntegral.integral_mono_on hpos.le hint intervalIntegrable_const
          (fun t _ => (hpt t).1.2)
        simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using hi
    have hnr : n = (r : ℤ) := by
      rcases lt_trichotomy n (r : ℤ) with hlt | he | hgt
      · obtain ⟨x, hx, hl⟩ := (hbound.and ((hlim n).1 hlt)).exists
        exact False.elim ((not_le_of_gt (mul_lt_mul_of_pos_right
          (show (n : ℝ) + 1/4 < (n : ℝ) + 1/2 by linarith) hpos)) (hl.trans hx.2))
      · exact he
      · obtain ⟨x, hx, hu⟩ := (hbound.and ((hlim n).2 hgt)).exists
        exact False.elim ((not_le_of_gt (mul_lt_mul_of_pos_right
          (show (n : ℝ) - 1/2 < (n : ℝ) - 1/4 by linarith) hpos)) (hx.1.trans hu))
    rw [hn', hnr]
  obtain ⟨L₁, U, hUopen, hUconn, h1U, hreach, hm₁, hag₁, hne₁, han, hlim₁, L₂, hm₂, hag₂⟩ := h E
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
    clampLogDeriv L₁ (Module.finrank ℤ E.toAffine.Point) (hm₁ 1 h1U) hne₁ han hlim₁
  have hord₂ : meromorphicOrderAt L₂ 1 =
      ((Module.finrank ℤ E.toAffine.Point : ℤ) : WithTop ℤ) := by
    rw [← meromorphicOrderAt_congr hev1]
    exact hord₁
  refine ⟨L₂, ⟨hm₂, hag₂⟩, ?_⟩
  rw [hord₂]
  norm_cast

