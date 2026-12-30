import Mathlib

theorem Conjectures.LanglandsBridges.DanusFixedLiftAdmissibility : (by
  classical
  exact
    ∀ (G V W : Type) [Group G] [AddCommGroup V] [Module ℂ V]
      [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G V)
      (τ : Representation ℂ G W) (K : Subgroup G)
      (U F : Submodule ℂ V) (D : Submodule ℂ W)
      [FiniteDimensional ℂ F] (π : U →ₗ[ℂ] W) (p : Module.End ℂ V),
      (∀ x, x ∈ F ↔ ∀ g ∈ K, ρ g x = x) →
      (∀ x, x ∈ D ↔ ∀ g ∈ K, τ g x = x) →
      (∀ x, p x ∈ F) →
      (∀ x, p x - x ∈ Submodule.span ℂ
        {y | ∃ g ∈ K, y = ρ g x - x}) →
      Function.Surjective π →
      (∀ x : U, ∀ g ∈ K, ∃ y : U, y.val = ρ g x.val ∧ π y = τ g (π x)) →
      (∀ w ∈ D, ∃ x : U, x.val ∈ F ∧ π x = w) ∧
      FiniteDimensional ℂ D ∧ Module.finrank ℂ D ≤ Module.finrank ℂ F) := by
  intro G V W _ _ _ _ _ ρ τ K U F D _ π p hF hD hpF hspan hsurj heq
  have hlift : ∀ w ∈ D, ∃ x : U, x.val ∈ F ∧ π x = w := by
    intro w hw
    obtain ⟨x, rfl⟩ := hsurj w
    have hfix := (hD _).1 hw
    have key : ∀ y ∈ Submodule.span ℂ {y | ∃ g ∈ K, y = ρ g x.val - x.val},
        ∃ z : U, z.val = y ∧ π z = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨g, hg, rfl⟩ := hy
        obtain ⟨z, hz, hπ⟩ := heq x g hg
        exact ⟨z - x, by simp [hz], by simp [hπ, hfix g hg]⟩
      | zero => exact ⟨0, by simp, by simp⟩
      | add a b _ _ ha hb =>
        obtain ⟨z1, h1, h1'⟩ := ha
        obtain ⟨z2, h2, h2'⟩ := hb
        exact ⟨z1 + z2, by simp [h1, h2], by simp [h1', h2']⟩
      | smul c a _ ha =>
        obtain ⟨z, h1, h1'⟩ := ha
        exact ⟨c • z, by simp [h1], by simp [h1']⟩
    obtain ⟨z, hz, hπ⟩ := key _ (hspan x.val)
    refine ⟨z + x, ?_, by simp [hπ]⟩
    simpa [hz] using hpF x.val
  let UF : Submodule ℂ V := U ⊓ F
  let f : UF →ₗ[ℂ] W := π.comp (Submodule.inclusion inf_le_left)
  have hle : D ≤ LinearMap.range f := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := hlift w hw
    exact ⟨⟨x.val, x.2, hx⟩, rfl⟩
  have : FiniteDimensional ℂ UF := Submodule.finiteDimensional_of_le (inf_le_right : UF ≤ F)
  have hDfin : FiniteDimensional ℂ D := Submodule.finiteDimensional_of_le hle
  refine ⟨hlift, hDfin, ?_⟩
  calc Module.finrank ℂ D ≤ Module.finrank ℂ (LinearMap.range f) := Submodule.finrank_mono hle
    _ ≤ Module.finrank ℂ UF := LinearMap.finrank_range_le f
    _ ≤ Module.finrank ℂ F := Submodule.finrank_mono inf_le_right
