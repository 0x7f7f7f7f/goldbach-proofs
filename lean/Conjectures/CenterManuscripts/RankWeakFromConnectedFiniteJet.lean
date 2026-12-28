import Mathlib

theorem Conjectures.CenterManuscripts.RankWeakFromConnectedFiniteJet : (((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ ContinuousAt L 1 ∧ (∀ᶠ s in nhdsWithin (1 : ℂ) {1}ᶜ, L s ≠ 0) ∧ (∀ k : ℕ, k < Module.finrank ℤ E.toAffine.Point → iteratedDeriv k L 1 = 0) ∧ iteratedDeriv (Module.finrank ℤ E.toAffine.Point) L 1 ≠ 0) ∧ (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s)))) → ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point)) := by
  intro h E hE
  have clampJet : ∀ (B : ℂ → ℂ) (r : ℕ), MeromorphicAt B 1 →
      ContinuousAt B 1 →
      (∀ᶠ s in nhdsWithin (1 : ℂ) {1}ᶜ, B s ≠ 0) →
      (∀ k : ℕ, k < r → iteratedDeriv k B 1 = 0) →
      iteratedDeriv r B 1 ≠ 0 →
      meromorphicOrderAt B 1 = ((r : ℤ) : WithTop ℤ) := by
    intro B r hmB hcont hne hvan hnon
    have htop : meromorphicOrderAt B 1 ≠ ⊤ := by
      intro htop
      have hzero : B =ᶠ[nhdsWithin (1 : ℂ) {1}ᶜ] 0 :=
        meromorphicOrderAt_eq_top_iff.mp htop
      obtain ⟨s, hs, hsne⟩ := (hzero.and hne).exists
      exact hsne (by simpa using hs)
    have hBana : AnalyticAt ℂ B 1 := by
      first
        | exact hmB.analyticAt hcont
        | exact MeromorphicAt.analyticAt hmB hcont
        | exact hmB.analyticAt_of_continuousAt hcont
    have hord : analyticOrderAt B 1 = (r : ℕ∞) :=
      (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hBana).mpr ⟨hvan, hnon⟩
    rw [hBana.meromorphicOrderAt_eq, hord, ENat.map_natCast]
  obtain ⟨h1, h2⟩ := h
  obtain ⟨L₁, U, hUopen, hUconn, h1U, hreach, hm₁, hag₁, hcont₁, hne₁, hvan₁,
    hnon₁⟩ := h1 E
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
    clampJet L₁ (Module.finrank ℤ E.toAffine.Point) (hm₁ 1 h1U) hcont₁ hne₁
      hvan₁ hnon₁
  have hord₂ : meromorphicOrderAt L₂ 1 =
      ((Module.finrank ℤ E.toAffine.Point : ℤ) : WithTop ℤ) := by
    rw [← meromorphicOrderAt_congr hev1]
    exact hord₁
  refine ⟨L₂, ⟨hm₂, hag₂⟩, ?_⟩
  rw [hord₂]
  norm_cast
