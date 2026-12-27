import Mathlib
open Filter Topology

theorem Conjectures.Bsd.MeromorphicHalfPlaneUniquenessApi : ∀ (L₁ L₂ : ℂ → ℂ), Meromorphic L₁ → Meromorphic L₂ → (∀ s : ℂ, 3 / 2 < s.re → L₁ s = L₂ s) → (∀ x : ℂ, L₁ =ᶠ[nhdsWithin x {x}ᶜ] L₂) ∧ meromorphicOrderAt L₁ 1 = meromorphicOrderAt L₂ 1 ∧ meromorphicTrailingCoeffAt L₁ 1 = meromorphicTrailingCoeffAt L₂ 1 := by
  intro L₁ L₂ h₁ h₂ hagree
  set A : Set ℂ := {x | L₁ =ᶠ[nhdsWithin x {x}ᶜ] L₂} with hA
  have hpick : ∀ {x y : ℂ} {t : Set ℂ}, IsOpen t → y ∈ t → y ≠ x →
      (∀ᶠ z in nhdsWithin y {y}ᶜ, L₁ z = L₂ z) →
      ∃ z ∈ t, z ≠ x ∧ z ≠ y ∧ L₁ z = L₂ z := by
    intro x y t htopen hy hyx hyA
    have hmem : t \ {x} ∈ nhds y :=
      (htopen.sdiff isClosed_singleton).mem_nhds ⟨hy, by simpa using hyx⟩
    obtain ⟨z, ⟨hzEq, hzmem⟩, hzy⟩ :=
      ((hyA.and (nhdsWithin_le_nhds hmem)).and self_mem_nhdsWithin).exists
    exact ⟨z, hzmem.1, by simpa using hzmem.2, by simpa using hzy, hzEq⟩
  have hopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨t, htopen, hxt, ht⟩ := mem_nhdsWithin.mp hx
    refine mem_nhds_iff.mpr ⟨t, ?_, htopen, hxt⟩
    intro y hy
    by_cases hyx : y = x
    · subst hyx
      exact hx
    · have hmem : t \ {x} ∈ nhds y :=
        (htopen.sdiff isClosed_singleton).mem_nhds ⟨hy, by simpa using hyx⟩
      filter_upwards [nhdsWithin_le_nhds hmem] with z hz
      exact ht ⟨hz.1, by simpa using hz.2⟩
  have hclosed : IsClosed A := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    have hfreq : ¬ ∃ᶠ z in nhdsWithin x {x}ᶜ, L₁ z = L₂ z := by
      intro hf
      exact hx ((MeromorphicAt.frequently_eq_iff_eventuallyEq (h₁ x) (h₂ x)).mp hf)
    have hev : ∀ᶠ z in nhdsWithin x {x}ᶜ, L₁ z ≠ L₂ z := by
      simpa [Filter.not_frequently] using hfreq
    obtain ⟨t, htopen, hxt, ht⟩ := mem_nhdsWithin.mp hev
    refine mem_nhds_iff.mpr ⟨t, ?_, htopen, hxt⟩
    intro y hy hyA
    by_cases hyx : y = x
    · subst hyx
      exact hx hyA
    · obtain ⟨z, hzt, hzx, -, hzEq⟩ := hpick htopen hy hyx hyA
      exact ht ⟨hzt, by simpa using hzx⟩ hzEq
  have h2 : (2 : ℂ) ∈ A := by
    have hmem : {s : ℂ | 3 / 2 < s.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hmem] with s hs
    exact hagree s hs
  have hAuniv : A = Set.univ := IsClopen.eq_univ (s := A) ⟨hclosed, hopen⟩ (⟨2, h2⟩ : A.Nonempty)
  have hall : ∀ x : ℂ, L₁ =ᶠ[nhdsWithin x {x}ᶜ] L₂ := by
    intro x
    have : x ∈ A := by rw [hAuniv]; exact Set.mem_univ x
    exact this
  have hord : meromorphicOrderAt L₁ 1 = meromorphicOrderAt L₂ 1 :=
    meromorphicOrderAt_congr (hall 1)
  have ht1 := (h₁ 1).tendsto_nhds_meromorphicTrailingCoeffAt
  have ht2 := (h₂ 1).tendsto_nhds_meromorphicTrailingCoeffAt
  have hfun : (fun z => (z - 1) ^ (-(meromorphicOrderAt L₁ 1).untop₀) • L₁ z) =ᶠ[nhdsWithin 1 {1}ᶜ]
      (fun z => (z - 1) ^ (-(meromorphicOrderAt L₂ 1).untop₀) • L₂ z) := by
    filter_upwards [hall 1] with z hz
    simp [hord, hz]
  exact ⟨hall, hord, tendsto_nhds_unique ht1 (ht2.congr' hfun.symm)⟩
