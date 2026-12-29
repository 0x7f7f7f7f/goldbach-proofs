import Mathlib

open Filter Topology

private noncomputable def auxPsi (k : ℕ) : ℝ :=
  (6 : ℝ) ^ k / ((6 : ℝ) ^ k + (3 : ℝ) ^ k + (2 : ℝ) ^ k)

private theorem auxPsi_pos (k : ℕ) : 0 < auxPsi k := by
  unfold auxPsi
  positivity

private theorem auxPsi_strictMono : StrictMono auxPsi := by
  apply strictMono_nat_of_lt_succ
  intro k
  unfold auxPsi
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h3 : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  have h6 : (0 : ℝ) < (6 : ℝ) ^ k := by positivity
  rw [pow_succ, pow_succ, pow_succ]
  nlinarith only [mul_pos h6 h3, mul_pos h6 h2]

theorem Conjectures.CenterManuscripts.RankWeakFromConnectedParallelCurrentDividerLimit : (((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ s : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L s ≠ 0) ∧ AnalyticAt ℂ L 1 ∧ Filter.Tendsto (fun r : ℝ => (1 / ‖L (1 + ((r : ℝ) : ℂ))‖) / (1 / ‖L (1 + ((r : ℝ) : ℂ))‖ + 1 / ‖L (1 + ((2 * r : ℝ) : ℂ))‖ + 1 / ‖L (1 + ((3 * r : ℝ) : ℂ))‖)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ((6 : ℝ) ^ (Module.finrank ℤ E.toAffine.Point) / ((6 : ℝ) ^ (Module.finrank ℤ E.toAffine.Point) + (3 : ℝ) ^ (Module.finrank ℤ E.toAffine.Point) + (2 : ℝ) ^ (Module.finrank ℤ E.toAffine.Point)))) ∧ ∃ L' : ℂ → ℂ, Meromorphic L' ∧ ∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) → ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point)) := by
  intro h E _
  obtain ⟨L, U, hUopen, hUconn, h1U, ⟨s0, hs0U, hs0re⟩, hLmero, hLagree,
    hLne, hLana, hLim, L', hL'mero, hL'agree⟩ := h E
  set k := Module.finrank ℤ E.toAffine.Point with hk
  have han_ne : analyticOrderAt L 1 ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    have htop' : ∀ᶠ s in 𝓝[≠] (1 : ℂ), L s = 0 := nhdsWithin_le_nhds htop
    obtain ⟨s, hs, hsne⟩ := (htop'.and hLne).exists
    exact hsne hs
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp han_ne
  have horder : meromorphicOrderAt L 1 = (n : WithTop ℤ) := by
    rw [hLana.meromorphicOrderAt_eq, ← hn]
    simp
  obtain ⟨g, hgana, hg1, hfact0⟩ :=
    (hLana.analyticOrderAt_ne_top).mp han_ne
  have hnat : analyticOrderNatAt L 1 = n := by
    unfold analyticOrderNatAt
    rw [← hn]
    simp
  rw [hnat] at hfact0
  have hfact : L =ᶠ[𝓝[≠] (1 : ℂ)] fun z => (z - 1) ^ n • g z :=
    hfact0.filter_mono nhdsWithin_le_nhds
  have hgcont : ContinuousAt g 1 := hgana.continuousAt
  have hgnorm : Tendsto (fun r : ℝ => ‖g (1 + (r : ℂ))‖) (𝓝[>] 0)
      (𝓝 ‖g 1‖) := by
    have h1 : Tendsto (fun r : ℝ => (1 : ℂ) + (r : ℂ)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous fun r : ℝ => (1 : ℂ) + (r : ℂ) := by fun_prop
      have := hc.continuousAt (x := 0)
      simpa using this.mono_left nhdsWithin_le_nhds
    exact (continuous_norm.tendsto _).comp (Tendsto.comp hgcont h1)
  have hgnorm2 : Tendsto (fun r : ℝ => ‖g (1 + ((2 * r : ℝ) : ℂ))‖)
      (𝓝[>] 0) (𝓝 ‖g 1‖) := by
    have h1 : Tendsto (fun r : ℝ => (1 : ℂ) + ((2 * r : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous fun r : ℝ => (1 : ℂ) + ((2 * r : ℝ) : ℂ) := by
        fun_prop
      have := hc.continuousAt (x := 0)
      simpa using this.mono_left nhdsWithin_le_nhds
    exact (continuous_norm.tendsto _).comp (Tendsto.comp hgcont h1)
  have hgnorm3 : Tendsto (fun r : ℝ => ‖g (1 + ((3 * r : ℝ) : ℂ))‖)
      (𝓝[>] 0) (𝓝 ‖g 1‖) := by
    have h1 : Tendsto (fun r : ℝ => (1 : ℂ) + ((3 * r : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous fun r : ℝ => (1 : ℂ) + ((3 * r : ℝ) : ℂ) := by
        fun_prop
      have := hc.continuousAt (x := 0)
      simpa using this.mono_left nhdsWithin_le_nhds
    exact (continuous_norm.tendsto _).comp (Tendsto.comp hgcont h1)
  have hcpos : 0 < ‖g 1‖ := norm_pos_iff.mpr hg1
  have htarget : Tendsto (fun r : ℝ =>
        1 / (1 + ‖g (1 + (r : ℂ))‖ / ((2 : ℝ) ^ n * ‖g (1 + ((2 * r : ℝ) : ℂ))‖) +
          ‖g (1 + (r : ℂ))‖ / ((3 : ℝ) ^ n * ‖g (1 + ((3 * r : ℝ) : ℂ))‖)))
      (𝓝[>] 0) (𝓝 (auxPsi n)) := by
    have hterm2 : Tendsto (fun r : ℝ =>
        ‖g (1 + (r : ℂ))‖ / ((2 : ℝ) ^ n * ‖g (1 + ((2 * r : ℝ) : ℂ))‖))
        (𝓝[>] 0) (𝓝 (‖g 1‖ / ((2 : ℝ) ^ n * ‖g 1‖))) :=
      hgnorm.div (tendsto_const_nhds.mul hgnorm2) (by positivity)
    have hterm3 : Tendsto (fun r : ℝ =>
        ‖g (1 + (r : ℂ))‖ / ((3 : ℝ) ^ n * ‖g (1 + ((3 * r : ℝ) : ℂ))‖))
        (𝓝[>] 0) (𝓝 (‖g 1‖ / ((3 : ℝ) ^ n * ‖g 1‖))) :=
      hgnorm.div (tendsto_const_nhds.mul hgnorm3) (by positivity)
    have hden : Tendsto (fun r : ℝ =>
        1 + ‖g (1 + (r : ℂ))‖ / ((2 : ℝ) ^ n * ‖g (1 + ((2 * r : ℝ) : ℂ))‖) +
          ‖g (1 + (r : ℂ))‖ / ((3 : ℝ) ^ n * ‖g (1 + ((3 * r : ℝ) : ℂ))‖))
        (𝓝[>] 0)
        (𝓝 (1 + ‖g 1‖ / ((2 : ℝ) ^ n * ‖g 1‖) +
          ‖g 1‖ / ((3 : ℝ) ^ n * ‖g 1‖))) :=
      (tendsto_const_nhds.add hterm2).add hterm3
    have hden_ne : (1 : ℝ) + ‖g 1‖ / ((2 : ℝ) ^ n * ‖g 1‖) +
        ‖g 1‖ / ((3 : ℝ) ^ n * ‖g 1‖) ≠ 0 := by positivity
    have hdiv : Tendsto (fun r : ℝ =>
        (1 : ℝ) / (1 + ‖g (1 + (r : ℂ))‖ /
            ((2 : ℝ) ^ n * ‖g (1 + ((2 * r : ℝ) : ℂ))‖) +
          ‖g (1 + (r : ℂ))‖ /
            ((3 : ℝ) ^ n * ‖g (1 + ((3 * r : ℝ) : ℂ))‖)))
        (𝓝[>] 0)
        (𝓝 ((1 : ℝ) / (1 + ‖g 1‖ / ((2 : ℝ) ^ n * ‖g 1‖) +
          ‖g 1‖ / ((3 : ℝ) ^ n * ‖g 1‖)))) :=
      tendsto_const_nhds.div hden hden_ne
    have heq : (1 : ℝ) / (1 + ‖g 1‖ / ((2 : ℝ) ^ n * ‖g 1‖) +
        ‖g 1‖ / ((3 : ℝ) ^ n * ‖g 1‖)) = auxPsi n := by
      unfold auxPsi
      have hcne : ‖g 1‖ ≠ 0 := hcpos.ne'
      have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
      have h3ne : (3 : ℝ) ^ n ≠ 0 := by positivity
      have h6ne : (6 : ℝ) ^ n ≠ 0 := by positivity
      have h6eq : (6 : ℝ) ^ n = (2 : ℝ) ^ n * (3 : ℝ) ^ n := by
        rw [← mul_pow]
        norm_num
      rw [h6eq]
      field_simp
    rwa [heq] at hdiv
  have hmap : ∀ c : ℝ, 0 < c →
      Tendsto (fun r : ℝ => (1 : ℂ) + ((c * r : ℝ) : ℂ)) (𝓝[>] 0)
        (𝓝[≠] 1) := by
    intro c hc
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hcont : Continuous fun r : ℝ => (1 : ℂ) + ((c * r : ℝ) : ℂ) := by
        fun_prop
      have := hcont.continuousAt (x := 0)
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have hr0 : 0 < r := hr
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro heq
      have hre := congrArg Complex.re heq
      have hre2 : (1 : ℝ) + c * r = 1 := by simpa using hre
      have hpos : 0 < c * r := mul_pos hc hr0
      linarith
  have hfact1 : ∀ᶠ (r : ℝ) in 𝓝[>] 0,
      L (1 + (r : ℂ)) = ((r : ℂ)) ^ n * g (1 + (r : ℂ)) := by
    have hcomp := hfact.comp_tendsto (hmap 1 one_pos)
    filter_upwards [hcomp] with r hr
    simpa using hr
  have hfact2 : ∀ᶠ r in 𝓝[>] 0,
      L (1 + ((2 * r : ℝ) : ℂ)) =
        ((2 * r : ℝ) : ℂ) ^ n * g (1 + ((2 * r : ℝ) : ℂ)) := by
    have hcomp := hfact.comp_tendsto (hmap 2 (by norm_num))
    filter_upwards [hcomp] with r hr
    simpa using hr
  have hfact3 : ∀ᶠ r in 𝓝[>] 0,
      L (1 + ((3 * r : ℝ) : ℂ)) =
        ((3 * r : ℝ) : ℂ) ^ n * g (1 + ((3 * r : ℝ) : ℂ)) := by
    have hcomp := hfact.comp_tendsto (hmap 3 (by norm_num))
    filter_upwards [hcomp] with r hr
    simpa using hr
  have hg_ne : ∀ᶠ z in 𝓝 (1 : ℂ), g z ≠ 0 := hgcont.eventually_ne hg1
  have hg1ne : ∀ᶠ (r : ℝ) in 𝓝[>] 0, g (1 + (r : ℂ)) ≠ 0 := by
    have h1 : Tendsto (fun r : ℝ => (1 : ℂ) + (r : ℂ)) (𝓝[>] 0) (𝓝 1) := by
      have hcont : Continuous fun r : ℝ => (1 : ℂ) + (r : ℂ) := by fun_prop
      have := hcont.continuousAt (x := 0)
      simpa using this.mono_left nhdsWithin_le_nhds
    exact h1.eventually hg_ne
  have hg2ne : ∀ᶠ r in 𝓝[>] 0, g (1 + ((2 * r : ℝ) : ℂ)) ≠ 0 := by
    have h1 : Tendsto (fun r : ℝ => (1 : ℂ) + ((2 * r : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 1) := by
      have hcont : Continuous fun r : ℝ => (1 : ℂ) + ((2 * r : ℝ) : ℂ) := by
        fun_prop
      have := hcont.continuousAt (x := 0)
      simpa using this.mono_left nhdsWithin_le_nhds
    exact h1.eventually hg_ne
  have hg3ne : ∀ᶠ r in 𝓝[>] 0, g (1 + ((3 * r : ℝ) : ℂ)) ≠ 0 := by
    have h1 : Tendsto (fun r : ℝ => (1 : ℂ) + ((3 * r : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 1) := by
      have hcont : Continuous fun r : ℝ => (1 : ℂ) + ((3 * r : ℝ) : ℂ) := by
        fun_prop
      have := hcont.continuousAt (x := 0)
      simpa using this.mono_left nhdsWithin_le_nhds
    exact h1.eventually hg_ne
  have hevent : (fun r : ℝ =>
        (1 / ‖L (1 + ((r : ℝ) : ℂ))‖) /
          (1 / ‖L (1 + ((r : ℝ) : ℂ))‖ +
            1 / ‖L (1 + ((2 * r : ℝ) : ℂ))‖ +
            1 / ‖L (1 + ((3 * r : ℝ) : ℂ))‖)) =ᶠ[𝓝[>] 0]
      (fun r : ℝ =>
        1 / (1 + ‖g (1 + (r : ℂ))‖ /
            ((2 : ℝ) ^ n * ‖g (1 + ((2 * r : ℝ) : ℂ))‖) +
          ‖g (1 + (r : ℂ))‖ /
            ((3 : ℝ) ^ n * ‖g (1 + ((3 * r : ℝ) : ℂ))‖))) := by
    filter_upwards [hfact1, hfact2, hfact3, hg1ne, hg2ne, hg3ne,
      self_mem_nhdsWithin] with r hf1 hf2 hf3 hg1' hg2' hg3' hr
    simp only [Set.mem_Ioi] at hr
    have hnorm1 : ‖L (1 + (r : ℂ))‖ = r ^ n * ‖g (1 + (r : ℂ))‖ := by
      rw [hf1, norm_mul, norm_pow]
      simp [abs_of_pos hr]
    have hnorm2 : ‖L (1 + ((2 * r : ℝ) : ℂ))‖ =
        (2 * r) ^ n * ‖g (1 + ((2 * r : ℝ) : ℂ))‖ := by
      rw [hf2, norm_mul, norm_pow]
      simp [abs_of_pos hr]
    have hnorm3 : ‖L (1 + ((3 * r : ℝ) : ℂ))‖ =
        (3 * r) ^ n * ‖g (1 + ((3 * r : ℝ) : ℂ))‖ := by
      rw [hf3, norm_mul, norm_pow]
      simp [abs_of_pos hr]
    rw [hnorm1, hnorm2, hnorm3, mul_pow, mul_pow]
    have hrne : r ^ n ≠ 0 := (pow_pos hr n).ne'
    have hg1ne' : ‖g (1 + (r : ℂ))‖ ≠ 0 := (norm_pos_iff.mpr hg1').ne'
    have hg2ne' : ‖g (1 + ((2 * r : ℝ) : ℂ))‖ ≠ 0 :=
      (norm_pos_iff.mpr hg2').ne'
    have hg3ne' : ‖g (1 + ((3 * r : ℝ) : ℂ))‖ ≠ 0 :=
      (norm_pos_iff.mpr hg3').ne'
    have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    have h3ne : (3 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
  have hlim_n : Tendsto (fun r : ℝ =>
        (1 / ‖L (1 + ((r : ℝ) : ℂ))‖) /
          (1 / ‖L (1 + ((r : ℝ) : ℂ))‖ +
            1 / ‖L (1 + ((2 * r : ℝ) : ℂ))‖ +
            1 / ‖L (1 + ((3 * r : ℝ) : ℂ))‖)) (𝓝[>] 0) (𝓝 (auxPsi n)) :=
    htarget.congr' hevent.symm
  have hpsi_eq : auxPsi n = auxPsi k := by
    have hLim' : Tendsto (fun r : ℝ =>
          (1 / ‖L (1 + ((r : ℝ) : ℂ))‖) /
            (1 / ‖L (1 + ((r : ℝ) : ℂ))‖ +
              1 / ‖L (1 + ((2 * r : ℝ) : ℂ))‖ +
              1 / ‖L (1 + ((3 * r : ℝ) : ℂ))‖)) (𝓝[>] 0) (𝓝 (auxPsi k)) := by
      simpa [auxPsi, hk] using hLim
    exact tendsto_nhds_unique hlim_n hLim'
  have hnk : n = k := auxPsi_strictMono.injective hpsi_eq
  have hdiff_mero : MeromorphicOn (L - L') U :=
    hLmero.sub hL'mero.meromorphicOn
  have heq_s0 : L =ᶠ[𝓝 s0] L' := by
    have hUev : ∀ᶠ s in 𝓝 s0, s ∈ U := hUopen.eventually_mem hs0U
    have hreev : ∀ᶠ s in 𝓝 s0, 3 / 2 < s.re := by
      have hcont : ContinuousAt Complex.re s0 := Complex.continuous_re.continuousAt
      exact hcont.eventually (lt_mem_nhds hs0re)
    filter_upwards [hUev, hreev] with s hsU hsre
    rw [hLagree s hsU hsre, hL'agree s hsre]
  have hdiff_top_s0 : meromorphicOrderAt (L - L') s0 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [heq_s0.filter_mono nhdsWithin_le_nhds] with s hs
    simp [hs]
  have hdiff_top_1 : meromorphicOrderAt (L - L') 1 = ⊤ := by
    by_contra hne
    exact (hdiff_mero.meromorphicOrderAt_ne_top_of_isPreconnected hUconn
      h1U hs0U hne) hdiff_top_s0
  have heq_1 : L =ᶠ[𝓝[≠] (1 : ℂ)] L' := by
    have hzero : ∀ᶠ s in 𝓝[≠] (1 : ℂ), (L - L') s = 0 := by
      rwa [meromorphicOrderAt_eq_top_iff] at hdiff_top_1
    filter_upwards [hzero] with s hs
    simp only [Pi.sub_apply, sub_eq_zero] at hs
    exact hs
  have horder' : meromorphicOrderAt L' 1 = (k : WithTop ℤ) := by
    rw [← meromorphicOrderAt_congr heq_1, horder, hnk]
  refine ⟨L', ⟨hL'mero, hL'agree⟩, ?_⟩
  rw [horder']
