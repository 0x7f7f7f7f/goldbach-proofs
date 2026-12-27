import Mathlib

theorem Conjectures.CenterManuscripts.RankCertifiedEllipticCaseFromMeromorphicNonneg : (∃ r : (ℚ × ℚ × ℚ × ℚ × ℚ) → ℕ, Computable r ∧ ∀ a, ∀ [h : (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).IsElliptic], r a = Module.finrank ℤ (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).toAffine.Point) → (∀ (a : (ℚ × ℚ × ℚ × ℚ × ℚ)), ∀ [h : (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).IsElliptic], ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).LSeries s) ∧ (∀ s : ℂ, 3 / 2 < s.re → ContinuousAt L s) ∧ (∀ z : ℂ, 0 ≤ meromorphicOrderAt L z) ∧ meromorphicOrderAt L 1 = (Module.finrank ℤ (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).toAffine.Point : WithTop ℤ)) → ((∃ r : (ℚ × ℚ × ℚ × ℚ × ℚ) → ℕ, Computable r ∧ ∀ a, ∀ [h : (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).IsElliptic], r a = Module.finrank ℤ (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).toAffine.Point ∧ ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).LSeries s) ∧ analyticOrderAt L 1 = (r a : ℕ∞))) := by
  intro hr hmer
  obtain ⟨r, hcomp, hrank⟩ := hr
  refine ⟨r, hcomp, fun a h => ?_⟩
  obtain ⟨L, hm, hag, hcont, hnonneg, hord⟩ := hmer a
  have key : ∀ z : ℂ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ L =ᶠ[nhdsWithin z {z}ᶜ] g :=
    fun z => ((hm z).meromorphicOrderAt_nonneg_iff).mp (hnonneg z)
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
        have h1 : ∀ᶠ x in nhdsWithin w {w}ᶜ, L x = g z0 x := by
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
    have ht2 : Filter.Tendsto (g s) (nhdsWithin s {s}ᶜ) (nhds (L s)) :=
      Filter.Tendsto.congr' (hgeq s)
        (((hcont s hs).tendsto).mono_left nhdsWithin_le_nhds)
    have hval : g s s = L s := tendsto_nhds_unique ht1 ht2
    dsimp only
    rw [hval]
    exact hag s hs
  · have hGana : AnalyticAt ℂ (fun z => g z z) 1 := (hgana 1).congr (hGerm 1).symm
    have hmero : meromorphicOrderAt (fun z => g z z) 1 = meromorphicOrderAt L 1 :=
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
