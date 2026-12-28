import Mathlib

theorem Conjectures.CenterManuscripts.RankEntireFromConnectedLeadingCoeffLimit : (((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ ∃ c : ℂ, c ≠ 0 ∧ Filter.Tendsto (fun s : ℂ => L s / (s - 1) ^ (Module.finrank ℤ E.toAffine.Point)) (nhdsWithin (1 : ℂ) {1}ᶜ) (nhds c)) ∧ (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ s : ℂ, 3 / 2 < s.re → ContinuousAt L s) ∧ (∀ z : ℂ, 0 ≤ meromorphicOrderAt L z)))) → ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ analyticOrderAt L 1 = (Module.finrank ℤ E.toAffine.Point : ℕ∞))) := by
  intro h E hE
  have clampLimit : ∀ (G : ℂ → ℂ) (r : ℕ) (c : ℂ), AnalyticAt ℂ G 1 → c ≠ 0 →
      Filter.Tendsto (fun s : ℂ => G s / (s - 1) ^ r)
        (nhdsWithin (1 : ℂ) {1}ᶜ) (nhds c) →
      analyticOrderAt G 1 = (r : ℕ∞) := by
    intro G r c hGana hc htend
    have hden : AnalyticAt ℂ (fun s : ℂ => (s - 1) ^ r) 1 := by fun_prop
    have hHmer : MeromorphicAt (fun s : ℂ => G s / (s - 1) ^ r) 1 :=
      hGana.meromorphicAt.div hden.meromorphicAt
    have hordH : meromorphicOrderAt (fun s : ℂ => G s / (s - 1) ^ r) 1 = 0 := by
      have hiff := tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero hHmer
      exact hiff.mp ⟨c, hc, htend⟩
    have hordG : meromorphicOrderAt G 1 = ((r : ℤ) : WithTop ℤ) := by
      have hdenord : meromorphicOrderAt (fun s : ℂ => (s - 1) ^ r) 1 =
          ((r : ℤ) : WithTop ℤ) := by
        first
          | exact fun_meromorphicOrderAt_pow_id_sub_const
          | simp [fun_meromorphicOrderAt_pow_id_sub_const]
          | exact_mod_cast fun_meromorphicOrderAt_pow_id_sub_const
      have hmul := fun_meromorphicOrderAt_mul
        (f := fun s : ℂ => G s / (s - 1) ^ r) (g := fun s : ℂ => (s - 1) ^ r)
        (x := (1 : ℂ)) hHmer hden.meromorphicAt
      have hcong : meromorphicOrderAt
          (fun s : ℂ => (G s / (s - 1) ^ r) * (s - 1) ^ r) 1 =
          meromorphicOrderAt G 1 := by
        apply meromorphicOrderAt_congr
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
        exact div_mul_cancel₀ (G s) (pow_ne_zero r hs1)
      rw [hcong, hordH, hdenord] at hmul
      simpa using hmul
    by_cases htop : analyticOrderAt G 1 = ⊤
    · exfalso
      have hmer : meromorphicOrderAt G 1 = ⊤ := by
        have e1 := hGana.meromorphicOrderAt_eq
        rw [htop] at e1
        exact e1.trans (by first | rfl | simp [ENat.map])
      rw [hordG] at hmer
      simp at hmer
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
      have hmer : meromorphicOrderAt G 1 = (n : WithTop ℤ) := by
        have e1 := hGana.meromorphicOrderAt_eq
        rw [← hn] at e1
        exact e1.trans (by first | rfl | simp [ENat.map] | norm_cast)
      rw [hordG] at hmer
      have hnr : n = r := by exact_mod_cast hmer.symm
      exact hn.symm.trans (by first | exact congrArg (fun m : ℕ => (m : ℕ∞)) hnr | (subst hnr; rfl))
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
  obtain ⟨h1, h2⟩ := h
  obtain ⟨L₁, U, hUopen, hUconn, h1U, hreach, hm₁, hag₁, c, hc, hlim₁⟩ := h1 E
  obtain ⟨L₂, hm₂, hag₂, hcont, hnonneg⟩ := h2 E
  obtain ⟨G, hGdiff, hGagree, hGana, hEq₂, hEq₁⟩ :=
    key L₂ L₁ U hm₂ hag₂ hcont hnonneg hUopen hUconn h1U hreach hm₁ hag₁
  have hlimG : Filter.Tendsto
      (fun s : ℂ => G s / (s - 1) ^ (Module.finrank ℤ E.toAffine.Point))
      (nhdsWithin (1 : ℂ) {1}ᶜ) (nhds c) := by
    apply Filter.Tendsto.congr' _ hlim₁
    filter_upwards [hEq₁] with s hs
    rw [hs]
  exact ⟨G, hGdiff, hGagree,
    clampLimit G (Module.finrank ℤ E.toAffine.Point) c hGana hc hlimG⟩
