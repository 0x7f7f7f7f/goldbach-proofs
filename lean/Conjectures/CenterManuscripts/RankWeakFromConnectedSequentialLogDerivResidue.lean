import Mathlib

theorem Conjectures.CenterManuscripts.RankWeakFromConnectedSequentialLogDerivResidue : (((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ s in nhdsWithin (1 : ℂ) {1}ᶜ, L s ≠ 0) ∧ ∃ u : ℕ → ℂ, (∀ k : ℕ, u k ∈ U ∧ u k ≠ 1) ∧ Filter.Tendsto u Filter.atTop (nhds (1 : ℂ)) ∧ Filter.Tendsto (fun k : ℕ => (u k - 1) * (deriv L (u k) / L (u k))) Filter.atTop (nhds (Module.finrank ℤ E.toAffine.Point : ℂ))) ∧ (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s)))) → ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point)) := by
  intro h E hE
  have clampSeq : ∀ (B : ℂ → ℂ) (r : ℕ), MeromorphicAt B 1 →
      (∀ᶠ s in nhdsWithin (1 : ℂ) {1}ᶜ, B s ≠ 0) →
      ∀ u : ℕ → ℂ, (∀ k : ℕ, u k ≠ 1) →
      Filter.Tendsto u Filter.atTop (nhds (1 : ℂ)) →
      Filter.Tendsto (fun k : ℕ => (u k - 1) * (deriv B (u k) / B (u k)))
        Filter.atTop (nhds (r : ℂ)) →
      meromorphicOrderAt B 1 = ((r : ℤ) : WithTop ℤ) := by
    intro B r hmB hne u hu1 hu hseq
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
    have huWithin : Filter.Tendsto u Filter.atTop (nhdsWithin (1 : ℂ) {1}ᶜ) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu,
        Filter.Eventually.of_forall (fun k => by simpa using hu1 k)⟩
    have hseqn : Filter.Tendsto
        (fun k : ℕ => (u k - 1) * (deriv B (u k) / B (u k)))
        Filter.atTop (nhds (n : ℂ)) :=
      hlimn.comp huWithin
    have hnr : n = (r : ℤ) := by
      have hcast : (n : ℂ) = (r : ℂ) := tendsto_nhds_unique hseqn hseq
      exact_mod_cast hcast
    rw [hn', hnr]
  obtain ⟨h1, h2⟩ := h
  obtain ⟨L₁, U, hUopen, hUconn, h1U, hreach, hm₁, hag₁, hne₁, u, huU, hu, hseq⟩ := h1 E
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
    clampSeq L₁ (Module.finrank ℤ E.toAffine.Point) (hm₁ 1 h1U) hne₁ u
      (fun k => (huU k).2) hu hseq
  have hord₂ : meromorphicOrderAt L₂ 1 =
      ((Module.finrank ℤ E.toAffine.Point : ℤ) : WithTop ℤ) := by
    rw [← meromorphicOrderAt_congr hev1]
    exact hord₁
  refine ⟨L₂, ⟨hm₂, hag₂⟩, ?_⟩
  rw [hord₂]
  norm_cast
