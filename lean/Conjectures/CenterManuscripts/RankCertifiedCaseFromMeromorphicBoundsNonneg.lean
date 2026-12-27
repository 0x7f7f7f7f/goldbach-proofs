import Mathlib

theorem Conjectures.CenterManuscripts.RankCertifiedCaseFromMeromorphicBoundsNonneg : (∃ r : (ℚ × ℚ × ℚ × ℚ × ℚ) → ℕ, Computable r ∧ ∀ a, ∀ [h : (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).IsElliptic], r a = Module.finrank ℤ (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).toAffine.Point) → (∀ (a : (ℚ × ℚ × ℚ × ℚ × ℚ)), ∀ [h : (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).IsElliptic], ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).LSeries s) ∧ meromorphicOrderAt L 1 ≤ (Module.finrank ℤ (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).toAffine.Point : WithTop ℤ)) → (∀ (a : (ℚ × ℚ × ℚ × ℚ × ℚ)), ∀ [h : (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).IsElliptic], ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).LSeries s) ∧ (∀ s : ℂ, 3 / 2 < s.re → ContinuousAt L s) ∧ (∀ z : ℂ, 0 ≤ meromorphicOrderAt L z) ∧ (Module.finrank ℤ (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).toAffine.Point : WithTop ℤ) ≤ meromorphicOrderAt L 1) → ((∃ r : (ℚ × ℚ × ℚ × ℚ × ℚ) → ℕ, Computable r ∧ ∀ a, ∀ [h : (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).IsElliptic], r a = Module.finrank ℤ (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).toAffine.Point ∧ ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).LSeries s) ∧ analyticOrderAt L 1 = (r a : ℕ∞))) := by
  intro hr hle hge
  obtain ⟨r, hcomp, hrank⟩ := hr
  refine ⟨r, hcomp, fun a h => ?_⟩
  obtain ⟨L₁, hm₁, hag₁, hle₁⟩ := hle a
  obtain ⟨L₂, hm₂, hag₂, hcont, hnonneg, hge₂⟩ := hge a
  have hsub : MeromorphicOn (L₁ - L₂) Set.univ := fun x _ => (hm₁ x).sub (hm₂ x)
  have hev2 : (L₁ - L₂) =ᶠ[nhdsWithin (2 : ℂ) {2}ᶜ] 0 := by
    have hopen : IsOpen {s : ℂ | 3 / 2 < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (hopen.mem_nhds (by norm_num : (3 / 2 : ℝ) < (2 : ℂ).re))] with s hs
    simp [hag₁ s hs, hag₂ s hs]
  have htop2 : meromorphicOrderAt (L₁ - L₂) 2 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    exact hev2
  have htop1 : meromorphicOrderAt (L₁ - L₂) 1 = ⊤ :=
    hsub.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ 2) (Set.mem_univ 1) htop2
  have hev1 : L₁ =ᶠ[nhdsWithin (1 : ℂ) {1}ᶜ] L₂ := by
    have htop := meromorphicOrderAt_eq_top_iff.mp htop1
    filter_upwards [htop] with s hs
    exact sub_eq_zero.mp (by simpa using hs)
  have hord : meromorphicOrderAt L₂ 1 = (Module.finrank ℤ (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).toAffine.Point : WithTop ℤ) :=
    le_antisymm (by rw [← meromorphicOrderAt_congr hev1]; exact hle₁) hge₂
  have key : ∀ z : ℂ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ L₂ =ᶠ[nhdsWithin z {z}ᶜ] g :=
    fun z => ((hm₂ z).meromorphicOrderAt_nonneg_iff).mp (hnonneg z)
  choose g hgana hgeq using key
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
        have h1 : ∀ᶠ x in nhdsWithin w {w}ᶜ, L₂ x = g z0 x := by
          have hd : dist w z0 < ε := lt_trans hdist (half_lt_self hε)
          have hopen : ∀ᶠ x in nhds w, dist x z0 < ε ∧ x ≠ z0 := by
            filter_upwards [Metric.ball_mem_nhds w (sub_pos.mpr hd),
              isOpen_compl_singleton.mem_nhds hwz] with x hx hx2
            refine ⟨?_, hx2⟩
            calc dist x z0 ≤ dist x w + dist w z0 := dist_triangle x w z0
              _ < (ε - dist w z0) + dist w z0 := by
                  have hx' : dist x w < ε - dist w z0 := by
                    simpa [Metric.mem_ball] using hx
                  linarith
              _ = ε := sub_add_cancel ε _
          exact eventually_nhdsWithin_of_eventually_nhds
            (hopen.mono fun x hx => hball hx.1 hx.2)
        exact (hgeq w).symm.trans h1
      have ht1 : Filter.Tendsto (g w) (nhdsWithin w {w}ᶜ) (nhds (g w w)) :=
        ((hgana w).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      have ht2 : Filter.Tendsto (g w) (nhdsWithin w {w}ᶜ) (nhds (g z0 w)) :=
        Filter.Tendsto.congr' hev.symm
          ((hwan.continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
      exact tendsto_nhds_unique ht1 ht2
  refine ⟨hrank a, fun z => g z z, ?_, ?_, ?_⟩
  · exact fun z0 =>
      (hgana z0).differentiableAt.congr_of_eventuallyEq (hGerm z0)
  · intro s hs
    have ht1 : Filter.Tendsto (g s) (nhdsWithin s {s}ᶜ) (nhds (g s s)) :=
      ((hgana s).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have ht2 : Filter.Tendsto (g s) (nhdsWithin s {s}ᶜ) (nhds (L₂ s)) :=
      Filter.Tendsto.congr' (hgeq s)
        (((hcont s hs).tendsto).mono_left nhdsWithin_le_nhds)
    have hval : g s s = L₂ s := tendsto_nhds_unique ht1 ht2
    dsimp only
    rw [hval]
    exact hag₂ s hs
  · have hGana : AnalyticAt ℂ (fun z => g z z) 1 := (hgana 1).congr (hGerm 1).symm
    have hmero : meromorphicOrderAt (fun z => g z z) 1 = meromorphicOrderAt L₂ 1 :=
      meromorphicOrderAt_congr
        (((hGerm 1).filter_mono nhdsWithin_le_nhds).trans (hgeq 1).symm)
    have h2 : ENat.map (Nat.cast : ℕ → ℤ)
        (analyticOrderAt (fun z => g z z) 1) =
        ENat.map (Nat.cast : ℕ → ℤ) (Module.finrank ℤ (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).toAffine.Point : ℕ∞) := by
      have e1 := hGana.meromorphicOrderAt_eq
      rw [hmero, hord] at e1
      exact e1.symm.trans (by first | rfl | simp [ENat.map] | norm_cast | exact_mod_cast rfl)
    have h3 : analyticOrderAt (fun z => g z z) 1 = (Module.finrank ℤ (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).toAffine.Point : ℕ∞) :=
      WithTop.map_injective (fun x y hxy => by exact_mod_cast hxy) h2
    rw [hrank a]
    exact h3
