import Mathlib

theorem Conjectures.CenterManuscripts.RankEntireFromConnectedTwoSidedEstimate : (((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ ∃ C : ℝ, ∃ δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ s : ℂ, dist s (1 : ℂ) < δ → s ≠ 1 → C⁻¹ * ‖s - 1‖ ^ (Module.finrank ℤ E.toAffine.Point) ≤ ‖L s‖ ∧ ‖L s‖ ≤ C * ‖s - 1‖ ^ (Module.finrank ℤ E.toAffine.Point)) ∧ (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ s : ℂ, 3 / 2 < s.re → ContinuousAt L s) ∧ (∀ z : ℂ, 0 ≤ meromorphicOrderAt L z)))) → ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ analyticOrderAt L 1 = (Module.finrank ℤ E.toAffine.Point : ℕ∞))) := by
  intro h E hE
  have clampEstimate : ∀ (G : ℂ → ℂ) (r : ℕ) (C : ℝ), AnalyticAt ℂ G 1 → 0 < C →
      (∀ᶠ s in nhdsWithin (1 : ℂ) {1}ᶜ,
        C⁻¹ ≤ ‖G s / (s - 1) ^ r‖ ∧ ‖G s / (s - 1) ^ r‖ ≤ C) →
      analyticOrderAt G 1 = (r : ℕ∞) := by
    intro G r C hGana hC hbdd
    have hden : AnalyticAt ℂ (fun s : ℂ => (s - 1) ^ r) 1 := by fun_prop
    have hHmer : MeromorphicAt (fun s : ℂ => G s / (s - 1) ^ r) 1 :=
      hGana.meromorphicAt.div hden.meromorphicAt
    have hordH : meromorphicOrderAt (fun s : ℂ => G s / (s - 1) ^ r) 1 = 0 := by
      have hnotneg : ¬ meromorphicOrderAt (fun s : ℂ => G s / (s - 1) ^ r) 1 < 0 := by
        intro hneg
        have htend := tendsto_cobounded_of_meromorphicOrderAt_neg hneg
        have hnorm : Filter.Tendsto (fun s : ℂ => ‖G s / (s - 1) ^ r‖)
            (nhdsWithin (1 : ℂ) {1}ᶜ) Filter.atTop :=
          tendsto_norm_cobounded_atTop.comp htend
        have hev := hnorm.eventually_gt_atTop C
        obtain ⟨s, hs, hb⟩ := (hev.and hbdd).exists
        exact absurd hb.2 (not_le.mpr hs)
      have hnotpos : ¬ 0 < meromorphicOrderAt (fun s : ℂ => G s / (s - 1) ^ r) 1 := by
        intro hpos
        have htend := tendsto_zero_of_meromorphicOrderAt_pos hpos
        have hnorm : Filter.Tendsto (fun s : ℂ => ‖G s / (s - 1) ^ r‖)
            (nhdsWithin (1 : ℂ) {1}ᶜ) (nhds 0) := by
          simpa using htend.norm
        have hev := hnorm.eventually (Iio_mem_nhds (inv_pos.mpr hC))
        obtain ⟨s, hs, hb⟩ := (hev.and hbdd).exists
        exact absurd hb.1 (not_le.mpr hs)
      exact le_antisymm (le_of_not_gt hnotpos) (le_of_not_gt hnotneg)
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
  obtain ⟨L₁, U, hUopen, hUconn, h1U, hreach, hm₁, hag₁, C, δ, hC, hδ, hest⟩ := h1 E
  obtain ⟨L₂, hm₂, hag₂, hcont, hnonneg⟩ := h2 E
  obtain ⟨G, hGdiff, hGagree, hGana, hEq₂, hEq₁⟩ :=
    key L₂ L₁ U hm₂ hag₂ hcont hnonneg hUopen hUconn h1U hreach hm₁ hag₁
  have hbddG : ∀ᶠ s in nhdsWithin (1 : ℂ) {1}ᶜ,
      C⁻¹ ≤ ‖G s / (s - 1) ^ (Module.finrank ℤ E.toAffine.Point)‖ ∧
      ‖G s / (s - 1) ^ (Module.finrank ℤ E.toAffine.Point)‖ ≤ C := by
    filter_upwards [hEq₁,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (1 : ℂ) hδ),
      self_mem_nhdsWithin] with s hs hball hsne
    have hs1 : s ≠ 1 := by simpa using hsne
    obtain ⟨hlo, hhi⟩ := hest s (by simpa [Metric.mem_ball] using hball) hs1
    have hpow : (0 : ℝ) < ‖s - 1‖ ^ (Module.finrank ℤ E.toAffine.Point) :=
      pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hs1)) _
    have e : ‖G s / (s - 1) ^ (Module.finrank ℤ E.toAffine.Point)‖ =
        ‖L₁ s‖ / ‖s - 1‖ ^ (Module.finrank ℤ E.toAffine.Point) := by
      rw [← hs, norm_div, norm_pow]
    rw [e]
    exact ⟨(le_div_iff₀ hpow).mpr hlo, (div_le_iff₀ hpow).mpr hhi⟩
  exact ⟨G, hGdiff, hGagree,
    clampEstimate G (Module.finrank ℤ E.toAffine.Point) C hGana hC hbddG⟩
