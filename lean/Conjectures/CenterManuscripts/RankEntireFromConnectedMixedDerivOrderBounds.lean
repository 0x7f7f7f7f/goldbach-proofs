import Mathlib

theorem Conjectures.CenterManuscripts.RankEntireFromConnectedMixedDerivOrderBounds : ((((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (Module.finrank ℤ E.toAffine.Point : WithTop ℤ) ≤ meromorphicOrderAt L 1) ∧ (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ s : ℂ, 3 / 2 < s.re → ContinuousAt L s) ∧ (∀ z : ℂ, 0 ≤ meromorphicOrderAt L z) ∧ ContinuousAt L 1 ∧ iteratedDeriv (Module.finrank ℤ E.toAffine.Point) L 1 ≠ 0)) ∨ ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ ContinuousAt L 1 ∧ ∀ k : ℕ, k < Module.finrank ℤ E.toAffine.Point → iteratedDeriv k L 1 = 0) ∧ (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ s : ℂ, 3 / 2 < s.re → ContinuousAt L s) ∧ (∀ z : ℂ, 0 ≤ meromorphicOrderAt L z) ∧ meromorphicOrderAt L 1 ≤ (Module.finrank ℤ E.toAffine.Point : WithTop ℤ))) ∨ ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ s : ℂ, 3 / 2 < s.re → ContinuousAt L s) ∧ (∀ z : ℂ, 0 ≤ meromorphicOrderAt L z) ∧ ContinuousAt L 1 ∧ ∀ k : ℕ, k < Module.finrank ℤ E.toAffine.Point → iteratedDeriv k L 1 = 0) ∧ (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 ≤ (Module.finrank ℤ E.toAffine.Point : WithTop ℤ))) ∨ ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ s : ℂ, 3 / 2 < s.re → ContinuousAt L s) ∧ (∀ z : ℂ, 0 ≤ meromorphicOrderAt L z) ∧ (Module.finrank ℤ E.toAffine.Point : WithTop ℤ) ≤ meromorphicOrderAt L 1) ∧ (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ ContinuousAt L 1 ∧ iteratedDeriv (Module.finrank ℤ E.toAffine.Point) L 1 ≠ 0)))) → ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ analyticOrderAt L 1 = (Module.finrank ℤ E.toAffine.Point : ℕ∞))) := by
  intro h E hE
  have upgrade : ∀ (F G : ℂ → ℂ), F =ᶠ[nhdsWithin (1 : ℂ) {1}ᶜ] G →
      ContinuousAt F 1 → ContinuousAt G 1 → F =ᶠ[nhds (1 : ℂ)] G := by
    intro F G hpunct hF hG
    have hval : F 1 = G 1 := by
      have ht1 : Filter.Tendsto F (nhdsWithin (1 : ℂ) {1}ᶜ) (nhds (F 1)) :=
        (hF.tendsto).mono_left nhdsWithin_le_nhds
      have ht2 : Filter.Tendsto F (nhdsWithin (1 : ℂ) {1}ᶜ) (nhds (G 1)) :=
        Filter.Tendsto.congr' hpunct.symm ((hG.tendsto).mono_left nhdsWithin_le_nhds)
      exact tendsto_nhds_unique ht1 ht2
    have hnear : ∀ᶠ x in nhds (1 : ℂ), x ≠ 1 → F x = G x :=
      eventually_nhdsWithin_iff.mp hpunct
    filter_upwards [hnear] with x hx
    by_cases hx1 : x = 1
    · rw [hx1]; exact hval
    · exact hx hx1
  have clampLow : ∀ (G : ℂ → ℂ) (r : ℕ), AnalyticAt ℂ G 1 →
      (r : WithTop ℤ) ≤ meromorphicOrderAt G 1 →
      iteratedDeriv r G 1 ≠ 0 → analyticOrderAt G 1 = (r : ℕ∞) := by
    intro G r hGana hge hnon
    by_cases htop : analyticOrderAt G 1 = ⊤
    · exfalso
      apply hnon
      have hmer : meromorphicOrderAt G 1 = ⊤ := by
        have e1 := hGana.meromorphicOrderAt_eq
        rw [htop] at e1
        exact e1.trans (by first | rfl | simp [ENat.map])
      have hpunct : G =ᶠ[nhdsWithin (1 : ℂ) {1}ᶜ] 0 :=
        meromorphicOrderAt_eq_top_iff.mp hmer
      have hev : G =ᶠ[nhds (1 : ℂ)] 0 :=
        upgrade G 0 hpunct hGana.continuousAt (by fun_prop)
      rw [hev.iteratedDeriv_eq r]
      simp
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
      obtain ⟨hvan, hnonn⟩ :=
        (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hGana).mp hn.symm
      have hmer : meromorphicOrderAt G 1 = (n : WithTop ℤ) := by
        have e1 := hGana.meromorphicOrderAt_eq
        rw [← hn] at e1
        exact e1.trans (by first | rfl | simp [ENat.map] | norm_cast)
      rw [hmer] at hge
      have hnr : r ≤ n := by exact_mod_cast hge
      have hnr' : n = r := by
        by_contra hne
        exact hnon (hvan r (lt_of_le_of_ne hnr (fun h => hne h.symm)))
      exact hn.symm.trans (by first | exact congrArg (fun m : ℕ => (m : ℕ∞)) hnr' | (subst hnr'; rfl))
  have clampUp : ∀ (G : ℂ → ℂ) (r : ℕ), AnalyticAt ℂ G 1 →
      meromorphicOrderAt G 1 ≤ (r : WithTop ℤ) →
      (∀ k : ℕ, k < r → iteratedDeriv k G 1 = 0) →
      analyticOrderAt G 1 = (r : ℕ∞) := by
    intro G r hGana hle hvanUp
    by_cases htop : analyticOrderAt G 1 = ⊤
    · exfalso
      have hmer : meromorphicOrderAt G 1 = ⊤ := by
        have e1 := hGana.meromorphicOrderAt_eq
        rw [htop] at e1
        exact e1.trans (by first | rfl | simp [ENat.map])
      rw [hmer] at hle
      exact absurd hle (by simp)
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
      obtain ⟨hvan, hnonn⟩ :=
        (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hGana).mp hn.symm
      have hmer : meromorphicOrderAt G 1 = (n : WithTop ℤ) := by
        have e1 := hGana.meromorphicOrderAt_eq
        rw [← hn] at e1
        exact e1.trans (by first | rfl | simp [ENat.map] | norm_cast)
      rw [hmer] at hle
      have hnr : n ≤ r := by exact_mod_cast hle
      have hnr' : n = r := by
        by_contra hne
        exact hnonn (hvanUp n (lt_of_le_of_ne hnr hne))
      exact hn.symm.trans (by first | exact congrArg (fun m : ℕ => (m : ℕ∞)) hnr' | (subst hnr'; rfl))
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
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨L₁, U, hUopen, hUconn, h1U, hreach, hm₁, hag₁, hlow₁⟩ := h1 E
    obtain ⟨L₂, hm₂, hag₂, hcont, hnonneg, hcont₂, hnon₂⟩ := h2 E
    obtain ⟨G, hGdiff, hGagree, hGana, hEq₂, hEq₁⟩ :=
      key L₂ L₁ U hm₂ hag₂ hcont hnonneg hUopen hUconn h1U hreach hm₁ hag₁
    have hgeG : (Module.finrank ℤ E.toAffine.Point : WithTop ℤ) ≤
        meromorphicOrderAt G 1 := by
      rw [← meromorphicOrderAt_congr hEq₁]
      exact hlow₁
    have hnonG : iteratedDeriv (Module.finrank ℤ E.toAffine.Point) G 1 ≠ 0 := by
      rw [← (upgrade L₂ G hEq₂ hcont₂ hGana.continuousAt).iteratedDeriv_eq
        (Module.finrank ℤ E.toAffine.Point)]
      exact hnon₂
    exact ⟨G, hGdiff, hGagree,
      clampLow G (Module.finrank ℤ E.toAffine.Point) hGana hgeG hnonG⟩
  · obtain ⟨L₁, U, hUopen, hUconn, h1U, hreach, hm₁, hag₁, hcont₁, hvan₁⟩ := h1 E
    obtain ⟨L₂, hm₂, hag₂, hcont, hnonneg, hup₂⟩ := h2 E
    obtain ⟨G, hGdiff, hGagree, hGana, hEq₂, hEq₁⟩ :=
      key L₂ L₁ U hm₂ hag₂ hcont hnonneg hUopen hUconn h1U hreach hm₁ hag₁
    have hleG : meromorphicOrderAt G 1 ≤
        (Module.finrank ℤ E.toAffine.Point : WithTop ℤ) := by
      rw [← meromorphicOrderAt_congr hEq₂]
      exact hup₂
    have hvanG : ∀ k : ℕ, k < Module.finrank ℤ E.toAffine.Point →
        iteratedDeriv k G 1 = 0 := by
      intro k hk
      rw [← (upgrade L₁ G hEq₁ hcont₁ hGana.continuousAt).iteratedDeriv_eq k]
      exact hvan₁ k hk
    exact ⟨G, hGdiff, hGagree,
      clampUp G (Module.finrank ℤ E.toAffine.Point) hGana hleG hvanG⟩
  · obtain ⟨L₁, hm₁, hag₁, hcont, hnonneg, hcont₁, hvan₁⟩ := h1 E
    obtain ⟨L₂, U, hUopen, hUconn, h1U, hreach, hm₂, hag₂, hup₂⟩ := h2 E
    obtain ⟨G, hGdiff, hGagree, hGana, hEq₁, hEq₂⟩ :=
      key L₁ L₂ U hm₁ hag₁ hcont hnonneg hUopen hUconn h1U hreach hm₂ hag₂
    have hleG : meromorphicOrderAt G 1 ≤
        (Module.finrank ℤ E.toAffine.Point : WithTop ℤ) := by
      rw [← meromorphicOrderAt_congr hEq₂]
      exact hup₂
    have hvanG : ∀ k : ℕ, k < Module.finrank ℤ E.toAffine.Point →
        iteratedDeriv k G 1 = 0 := by
      intro k hk
      rw [← (upgrade L₁ G hEq₁ hcont₁ hGana.continuousAt).iteratedDeriv_eq k]
      exact hvan₁ k hk
    exact ⟨G, hGdiff, hGagree,
      clampUp G (Module.finrank ℤ E.toAffine.Point) hGana hleG hvanG⟩
  · obtain ⟨L₁, hm₁, hag₁, hcont, hnonneg, hlow₁⟩ := h1 E
    obtain ⟨L₂, U, hUopen, hUconn, h1U, hreach, hm₂, hag₂, hcont₂, hnon₂⟩ := h2 E
    obtain ⟨G, hGdiff, hGagree, hGana, hEq₁, hEq₂⟩ :=
      key L₁ L₂ U hm₁ hag₁ hcont hnonneg hUopen hUconn h1U hreach hm₂ hag₂
    have hgeG : (Module.finrank ℤ E.toAffine.Point : WithTop ℤ) ≤
        meromorphicOrderAt G 1 := by
      rw [← meromorphicOrderAt_congr hEq₁]
      exact hlow₁
    have hnonG : iteratedDeriv (Module.finrank ℤ E.toAffine.Point) G 1 ≠ 0 := by
      rw [← (upgrade L₂ G hEq₂ hcont₂ hGana.continuousAt).iteratedDeriv_eq
        (Module.finrank ℤ E.toAffine.Point)]
      exact hnon₂
    exact ⟨G, hGdiff, hGagree,
      clampLow G (Module.finrank ℤ E.toAffine.Point) hGana hgeG hnonG⟩
