import Mathlib

theorem Conjectures.Liuxiv.Match : (by
  classical
  exact ∀ {G H : Type} [Group G] [Group H] (σ : G ≃* G) (τ : H ≃* H) (r : G →* H) (c : H), (∀ g, r (σ g) = c * τ (r g) * c⁻¹) → ∀ x y : G, (∃ g, y = g * x * (σ g)⁻¹) → ∀ z : H, ((∃ h, z = h * (r y * c) * (τ h)⁻¹) ↔ (∀ f : H → Prop, (∀ h w, f (h * w * (τ h)⁻¹) ↔ f w) → (f (r x * c) ↔ f z)))) := by
  intro G H _ _ σ τ r c hc x y hxy z
  have horb : ∀ x y : H, (∃ g, y = g * x * (τ g)⁻¹) ↔ (∀ f : H → Prop, (∀ g w, f (g * w * (τ g)⁻¹) ↔ f w) → (f x ↔ f y)) := by
    intro x y
    constructor
    · rintro ⟨g, rfl⟩ f hf
      exact (hf g x).symm
    · intro h
      apply (h (fun z => ∃ a, z = a * x * (τ a)⁻¹) ?_).mp
      · exact ⟨1, by simp⟩
      · intro g z
        constructor
        · rintro ⟨a, ha⟩
          refine ⟨g⁻¹ * a, ?_⟩
          rw [map_mul, map_inv]
          calc
            z = g⁻¹ * (g * z * (τ g)⁻¹) * τ g := by group
            _ = _ := by rw [ha]; group
        · rintro ⟨a, rfl⟩
          refine ⟨g * a, ?_⟩
          rw [map_mul]
          group
  have ht : ∃ h : H, r y * c = h * (r x * c) * (τ h)⁻¹ := by
    obtain ⟨g, rfl⟩ := hxy
    refine ⟨r g, ?_⟩
    rw [map_mul, map_mul, map_inv, hc]
    group
  rw [horb]
  have he := (horb _ _).mp ht
  exact ⟨fun h f hf => (he f hf).trans (h f hf), fun h f hf => (he f hf).symm.trans (h f hf)⟩
