import Mathlib

theorem Conjectures.CenterManuscripts.RankEntireFromConnectedDomainNonnegOrderBounds : ((((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 ≤ (Module.finrank ℤ E.toAffine.Point : WithTop ℤ)) ∧ (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ s : ℂ, 3 / 2 < s.re → ContinuousAt L s) ∧ (∀ z : ℂ, 0 ≤ meromorphicOrderAt L z) ∧ (Module.finrank ℤ E.toAffine.Point : WithTop ℤ) ≤ meromorphicOrderAt L 1)) ∨ ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ s : ℂ, 3 / 2 < s.re → ContinuousAt L s) ∧ (∀ z : ℂ, 0 ≤ meromorphicOrderAt L z) ∧ meromorphicOrderAt L 1 ≤ (Module.finrank ℤ E.toAffine.Point : WithTop ℤ)) ∧ (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (Module.finrank ℤ E.toAffine.Point : WithTop ℤ) ≤ meromorphicOrderAt L 1)))) → ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ analyticOrderAt L 1 = (Module.finrank ℤ E.toAffine.Point : ℕ∞))) := by
  intro h E hE
  have key : ∀ (A B : ℂ → ℂ) (U : Set ℂ), Meromorphic A →
      (∀ s : ℂ, 3 / 2 < s.re → A s = E.LSeries s) →
      (∀ s : ℂ, 3 / 2 < s.re → ContinuousAt A s) →
      (∀ z : ℂ, 0 ≤ meromorphicOrderAt A z) →
      IsOpen U → IsConnected U → (1 : ℂ) ∈ U →
      (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) →
      MeromorphicOn B U →
      (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → B s = E.LSeries s) →
      ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
        (∀ s : ℂ, 3 / 2 < s.re → G s = E.LSeries s) ∧ AnalyticAt ℂ G 1 ∧
        A =ᶠ[nhdsWithin (1 : ℂ) {1}ᶜ] G ∧ B =ᶠ[nhdsWithin (1 : ℂ) {1}ᶜ] G := by
    intro A B U hmA hagA hcontA hnonneg hUopen hUconn h1U hreach hmB hagB
    obtain ⟨s0, hs0U, hs0re⟩ := hreach
    have hsub : MeromorphicOn (B - A) U :=
      fun x hx => (hmB x hx).sub (hmA x)
    have hev0 : (B - A) =ᶠ[nhdsWithin s0 {s0}ᶜ] 0 := by
      have hopen : IsOpen {s : ℂ | 3 / 2 < s.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((hUopen.inter hopen).mem_nhds ⟨hs0U, hs0re⟩)] with s hs
      simp [hagB s hs.1 hs.2, hagA s hs.2]
    have htop0 : meromorphicOrderAt (B - A) s0 = ⊤ := by
      rw [meromorphicOrderAt_eq_top_iff]
      exact hev0
    have htop1 : meromorphicOrderAt (B - A) 1 = ⊤ :=
      hsub.meromorphicOrderAt_eq_top_of_isPreconnected
        hUconn.isPreconnected hs0U h1U htop0
    have hev1 : B =ᶠ[nhdsWithin (1 : ℂ) {1}ᶜ] A := by
      have htop := meromorphicOrderAt_eq_top_iff.mp htop1
      filter_upwards [htop] with s hs
      exact sub_eq_zero.mp (by simpa using hs)
    have hrep : ∀ z : ℂ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ A =ᶠ[nhdsWithin z {z}ᶜ] g :=
      fun z => ((hmA z).meromorphicOrderAt_nonneg_iff).mp (hnonneg z)
    choose g hgana hgeq using hrep
    have hGerm : ∀ z0 : ℂ, (fun z => g z z) =ᶠ[nhds z0] g z0 := by
      intro z0
      obtain ⟨ε, hε, hball⟩ :=
        Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hgeq z0))
      filter_upwards [Metric.ball_mem_nhds z0 (half_pos hε),
        (hgana z0).eventually_analyticAt] with w hw hwan
      by_cases hwz : w = z0
      · rw [hwz]
      · have hdist : dist w z0 < ε / 2 := by
          simpa [Metric.mem_ball] using hw
        have hev : g w =ᶠ[nhdsWithin w {w}ᶜ] g z0 := by
          have h1 : ∀ᶠ x in nhdsWithin w {w}ᶜ, A x = g z0 x := by
            have hd : dist w z0 < ε := lt_trans hdist (half_lt_self hε)
            have hopen : ∀ᶠ x in nhds w, dist x z0 < ε ∧ x ≠ z0 := by
              filter_upwards [Metric.ball_mem_nhds w (sub_pos.mpr hd),
                isOpen_compl_singleton.mem_nhds hwz] with x hx hx2
              refine ⟨?_, hx2⟩
              have hx' : dist x w < ε - dist w z0 := by
                simpa [Metric.mem_ball] using hx
              have htri := dist_triangle x w z0
              linarith
            exact eventually_nhdsWithin_of_eventually_nhds
              (hopen.mono fun x hx => hball hx.1 hx.2)
          exact (hgeq w).symm.trans h1
        have ht1 : Filter.Tendsto (g w) (nhdsWithin w {w}ᶜ) (nhds (g w w)) :=
          ((hgana w).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
        have ht2 : Filter.Tendsto (g w) (nhdsWithin w {w}ᶜ) (nhds (g z0 w)) :=
          Filter.Tendsto.congr' hev.symm
            ((hwan.continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
        exact tendsto_nhds_unique ht1 ht2
    have hGdiff : Differentiable ℂ (fun z => g z z) := fun z0 =>
      (hgana z0).differentiableAt.congr_of_eventuallyEq (hGerm z0)
    have hGana : AnalyticAt ℂ (fun z => g z z) 1 := (hgana 1).congr (hGerm 1).symm
    have hGagree : ∀ s : ℂ, 3 / 2 < s.re → (fun z => g z z) s = E.LSeries s := by
      intro s hs
      have ht1 : Filter.Tendsto (g s) (nhdsWithin s {s}ᶜ) (nhds (g s s)) :=
        ((hgana s).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      have ht2 : Filter.Tendsto (g s) (nhdsWithin s {s}ᶜ) (nhds (A s)) :=
        Filter.Tendsto.congr' (hgeq s)
          (((hcontA s hs).tendsto).mono_left nhdsWithin_le_nhds)
      have hval : g s s = A s := tendsto_nhds_unique ht1 ht2
      dsimp only
      rw [hval]
      exact hagA s hs
    have hpunct₂ : A =ᶠ[nhdsWithin (1 : ℂ) {1}ᶜ] (fun z => g z z) :=
      (hgeq 1).trans ((hGerm 1).filter_mono nhdsWithin_le_nhds).symm
    have hpunct₁ : B =ᶠ[nhdsWithin (1 : ℂ) {1}ᶜ] (fun z => g z z) :=
      hev1.trans hpunct₂
    exact ⟨fun z => g z z, hGdiff, hGagree, hGana, hpunct₂, hpunct₁⟩
  have finish : ∀ (A B : ℂ → ℂ) (G : ℂ → ℂ), Differentiable ℂ G →
      (∀ s : ℂ, 3 / 2 < s.re → G s = E.LSeries s) → AnalyticAt ℂ G 1 →
      A =ᶠ[nhdsWithin (1 : ℂ) {1}ᶜ] G → B =ᶠ[nhdsWithin (1 : ℂ) {1}ᶜ] G →
      meromorphicOrderAt A 1 ≤ (Module.finrank ℤ E.toAffine.Point : WithTop ℤ) →
      (Module.finrank ℤ E.toAffine.Point : WithTop ℤ) ≤ meromorphicOrderAt B 1 →
      ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
        (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
        analyticOrderAt L 1 = (Module.finrank ℤ E.toAffine.Point : ℕ∞) := by
    intro A B G hGdiff hGagree hGana hApunct hBpunct hle hge
    have hord : meromorphicOrderAt G 1 =
        (Module.finrank ℤ E.toAffine.Point : WithTop ℤ) :=
      le_antisymm (by rw [← meromorphicOrderAt_congr hApunct]; exact hle)
        (by rw [← meromorphicOrderAt_congr hBpunct]; exact hge)
    have h2 : ENat.map (Nat.cast : ℕ → ℤ) (analyticOrderAt G 1) =
        ENat.map (Nat.cast : ℕ → ℤ) (Module.finrank ℤ E.toAffine.Point : ℕ∞) := by
      have e1 := hGana.meromorphicOrderAt_eq
      rw [hord] at e1
      exact e1.symm.trans (by first | rfl | simp [ENat.map] | norm_cast | exact_mod_cast rfl)
    exact ⟨G, hGdiff, hGagree,
      WithTop.map_injective (fun x y hxy => by exact_mod_cast hxy) h2⟩
  rcases h with ⟨hup, hlow⟩ | ⟨hup, hlow⟩
  · obtain ⟨L₁, U, hUopen, hUconn, h1U, hreach, hm₁, hag₁, hle₁⟩ := hup E
    obtain ⟨L₂, hm₂, hag₂, hcont, hnonneg, hge₂⟩ := hlow E
    obtain ⟨G, hGdiff, hGagree, hGana, hEq₂, hEq₁⟩ :=
      key L₂ L₁ U hm₂ hag₂ hcont hnonneg hUopen hUconn h1U hreach hm₁ hag₁
    exact finish L₁ L₂ G hGdiff hGagree hGana hEq₁ hEq₂ hle₁ hge₂
  · obtain ⟨L₁, hm₁, hag₁, hcont, hnonneg, hle₁⟩ := hup E
    obtain ⟨L₂, U, hUopen, hUconn, h1U, hreach, hm₂, hag₂, hge₂⟩ := hlow E
    obtain ⟨G, hGdiff, hGagree, hGana, hEq₁, hEq₂⟩ :=
      key L₁ L₂ U hm₁ hag₁ hcont hnonneg hUopen hUconn h1U hreach hm₂ hag₂
    exact finish L₁ L₂ G hGdiff hGagree hGana hEq₁ hEq₂ hle₁ hge₂
