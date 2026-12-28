import Mathlib

theorem Conjectures.Liuxiv.Transfer : (by
  classical
  exact ∀ {G H : Type} [Group G] [Group H] (σ : G ≃* G) (τ : H ≃* H) (r : G →* H) (c : H), (∀ g, r (σ g) = c * τ (r g) * c⁻¹) → ∀ x y : G, (∃ g, y = g * x * (σ g)⁻¹) → ∃ h : H, r y * c = h * (r x * c) * (τ h)⁻¹) := by
  rintro G H _ _ σ τ r c hc x y ⟨g,rfl⟩
  refine ⟨r g,?_⟩
  rw [map_mul,map_mul,map_inv,hc]
  group
