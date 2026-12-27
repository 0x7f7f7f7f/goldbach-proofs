import Mathlib

theorem Conjectures.CenterManuscripts.RankWeakBsdFromDerivBounds : (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ ∀ k : ℕ, k < Module.finrank ℤ E.toAffine.Point → iteratedDeriv k L 1 = 0) → (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ iteratedDeriv (Module.finrank ℤ E.toAffine.Point) L 1 ≠ 0) → ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point)) := by
  intro hvan hnon E hE
  obtain ⟨L₁, hd₁, hag₁, hvan₁⟩ := hvan E
  obtain ⟨L₂, hd₂, hag₂, hnon₂⟩ := hnon E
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
  have hnon₁ : iteratedDeriv (Module.finrank ℤ E.toAffine.Point) L₁ 1 ≠ 0 :=
    heq.symm ▸ hnon₂
  have hord : analyticOrderAt L₁ 1 =
      (Module.finrank ℤ E.toAffine.Point : ℕ∞) :=
    (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hd₁.analyticAt 1)).mpr
      ⟨hvan₁, hnon₁⟩
  refine ⟨L₁, ⟨fun z => (hd₁.analyticAt z).meromorphicAt, hag₁⟩, ?_⟩
  have hana : AnalyticAt ℂ L₁ 1 := hd₁.analyticAt 1
  rw [hana.meromorphicOrderAt_eq, hord]
  simp
