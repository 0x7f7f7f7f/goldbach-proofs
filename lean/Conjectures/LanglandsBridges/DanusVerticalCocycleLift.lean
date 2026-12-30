import Mathlib

theorem Conjectures.LanglandsBridges.DanusVerticalCocycleLift : (by
  classical
  exact
    ∀ (Γ H E B : Type) [Group Γ] [Group H] [Group E] [Group B]
      (j : H →* Γ) (p : E →* B) (s : Γ →* E) (t : H →* E),
      (∀ h, p (t h) = p (s (j h))) →
      (∀ c : H → E, (∀ h, c h ∈ p.ker) →
        (∀ g h, c (g*h) = c g * s (j g) * c h * (s (j g))⁻¹) →
        ∃ (z : Γ → E) (u : ↥p.ker),
          (∀ x, z x ∈ p.ker) ∧ (∀ x y, z (x*y) = z x * s x * z y * (s x)⁻¹) ∧
          ∀ h, c h = u.val * z (j h) * s (j h) * u.val⁻¹ * (s (j h))⁻¹) →
      ∃ r : Γ →* E, p.comp r = p.comp s ∧ r.comp j = t) := by
  classical
  intro Γ H E B _ _ _ _ j p s t hp lift
  let c := fun h => t h * (s (j h))⁻¹
  obtain ⟨z,u,hz,he,hu⟩ := lift c (by intro h; simp [c,MonoidHom.mem_ker,hp]) (by
    intro g h
    simp only [c,map_mul]
    group)
  have h1 : z 1 = 1 := by
    simpa using (he 1 1).symm
  let r : Γ →* E :=
    { toFun := fun x => u.val * z x * s x * u.val⁻¹
      map_one' := by simp [h1]
      map_mul' := by intro x y; rw [he,map_mul]; group }
  refine ⟨r,?_,?_⟩
  · ext x
    change p (u.val * z x * s x * u.val⁻¹) = p (s x)
    simp [show p u.val = 1 from u.property, show p (z x) = 1 from hz x]
  · ext h
    change u.val * z (j h) * s (j h) * u.val⁻¹ = t h
    simpa [c] using (hu h).symm
