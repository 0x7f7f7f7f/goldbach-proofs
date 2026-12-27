import Mathlib

theorem Conjectures.CenterManuscripts.RankCertifiedEllipticCaseFromDerivBounds : (∃ r : (ℚ × ℚ × ℚ × ℚ × ℚ) → ℕ, Computable r ∧ ∀ a, ∀ [h : (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).IsElliptic], r a = Module.finrank ℤ (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).toAffine.Point) → (∀ (a : (ℚ × ℚ × ℚ × ℚ × ℚ)), ∀ [h : (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).IsElliptic], ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).LSeries s) ∧ ∀ k : ℕ, k < Module.finrank ℤ (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).toAffine.Point → iteratedDeriv k L 1 = 0) → (∀ (a : (ℚ × ℚ × ℚ × ℚ × ℚ)), ∀ [h : (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).IsElliptic], ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).LSeries s) ∧ iteratedDeriv (Module.finrank ℤ (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).toAffine.Point) L 1 ≠ 0) → ((∃ r : (ℚ × ℚ × ℚ × ℚ × ℚ) → ℕ, Computable r ∧ ∀ a, ∀ [h : (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).IsElliptic], r a = Module.finrank ℤ (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).toAffine.Point ∧ ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).LSeries s) ∧ analyticOrderAt L 1 = (r a : ℕ∞))) := by
  intro hr hvan hnon
  obtain ⟨r, hcomp, hrank⟩ := hr
  refine ⟨r, hcomp, fun a h => ?_⟩
  obtain ⟨L₁, hd₁, hag₁, hvan₁⟩ := hvan a
  obtain ⟨L₂, hd₂, hag₂, hnon₂⟩ := hnon a
  have hev : L₁ =ᶠ[nhds (2 : ℂ)] L₂ := by
    have hopen : IsOpen {s : ℂ | 3 / 2 < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (3 / 2 : ℝ) < (2 : ℂ).re)] with s hs
    rw [hag₁ s hs, hag₂ s hs]
  have heq : L₁ = L₂ := by
    have hana₁ : AnalyticOnNhd ℂ L₁ Set.univ := fun z _ => hd₁.analyticAt z
    have hana₂ : AnalyticOnNhd ℂ L₂ Set.univ := fun z _ => hd₂.analyticAt z
    have h := hana₁.eqOn_of_preconnected_of_eventuallyEq
      hana₂ isPreconnected_univ (Set.mem_univ (2 : ℂ)) hev
    exact funext fun z => h (Set.mem_univ z)
  refine ⟨hrank a, L₁, hd₁, hag₁, ?_⟩
  rw [hrank a]
  have hnon₁ : iteratedDeriv (Module.finrank ℤ (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).toAffine.Point) L₁ 1 ≠ 0 := heq.symm ▸ hnon₂
  exact (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hd₁.analyticAt 1)).mpr ⟨hvan₁, hnon₁⟩
