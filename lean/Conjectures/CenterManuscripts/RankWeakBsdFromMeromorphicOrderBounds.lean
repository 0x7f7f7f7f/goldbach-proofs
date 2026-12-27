import Mathlib

theorem Conjectures.CenterManuscripts.RankWeakBsdFromMeromorphicOrderBounds : (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 ≤ (Module.finrank ℤ E.toAffine.Point : WithTop ℤ)) → (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ (Module.finrank ℤ E.toAffine.Point : WithTop ℤ) ≤ meromorphicOrderAt L 1) → ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point)) := by
  intro hle hge E hE
  obtain ⟨L₁, hm₁, hag₁, hle₁⟩ := hle E
  obtain ⟨L₂, hm₂, hag₂, hge₂⟩ := hge E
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
    have h := meromorphicOrderAt_eq_top_iff.mp htop1
    filter_upwards [h] with s hs
    exact sub_eq_zero.mp (by simpa using hs)
  have hord : meromorphicOrderAt L₁ 1 = meromorphicOrderAt L₂ 1 :=
    meromorphicOrderAt_congr hev1
  refine ⟨L₁, ⟨hm₁, hag₁⟩, le_antisymm hle₁ ?_⟩
  rw [hord]
  exact hge₂
