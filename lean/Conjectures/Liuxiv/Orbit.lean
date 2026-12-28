import Mathlib

theorem Conjectures.Liuxiv.Orbit : (by
  classical
  exact ∀ {G : Type} [Group G] (σ : G ≃* G), ∀ x y : G, (∃ g, y = g * x * (σ g)⁻¹) ↔ (∀ f : G → Prop, (∀ g z, f (g * z * (σ g)⁻¹) ↔ f z) → (f x ↔ f y))) := by
  intro G _ σ x y
  constructor
  · rintro ⟨g,rfl⟩ f h
    exact (h g x).symm
  intro h
  let f := fun z => ∃ a : G, z = a * x * (σ a)⁻¹
  have hi (g z : G) : f (g * z * (σ g)⁻¹) ↔ f z := by
    constructor
    · rintro ⟨a,e⟩
      refine ⟨g⁻¹ * a,?_⟩
      rw [map_mul,map_inv,mul_inv_rev,inv_inv]
      calc
        z = g⁻¹ * (g * z * (σ g)⁻¹) * σ g := by group
        _ = _ := by rw [e];group
    · rintro ⟨a,rfl⟩
      exact ⟨g*a,by rw [map_mul, mul_inv_rev];group⟩
  exact (h f hi).mp ⟨1,by simp⟩
