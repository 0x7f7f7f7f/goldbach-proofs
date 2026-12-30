import Mathlib

theorem Conjectures.LanglandsBridges.DanusFixedCenterInjection : (by
  classical
  exact
    ∀ (Γ M E B : Type) [Group Γ] [CommGroup M] [CommGroup E] [CommGroup B]
      (α : Γ →* MulAut M) (β : Γ →* MulAut E) (γ : Γ →* MulAut B)
      (i : M →* E) (p : E →* B),
      Function.Injective i → i.range = p.ker →
      (∀ g x, i (α g x) = β g (i x)) → (∀ g y, p (β g y) = γ g (p y)) →
      (∀ b, (∀ g, γ g b = b) → ∃ e, p e = b ∧ ∀ g, β g e = e) →
      ∀ c d : Γ → M,
        ((∃ e : E, ∀ g, i (d g) = e * i (c g) * (β g e)⁻¹) ↔
        (∃ m : M, ∀ g, d g = m * c g * (α g m)⁻¹))) := by
  intro Γ M E B _ _ _ _ α β γ i p hi hker hαβ hβγ hlift c d
  have hp1 : ∀ m, p (i m) = 1 := fun m => by
    rw [← MonoidHom.mem_ker, ← hker]; exact ⟨m, rfl⟩
  constructor
  · rintro ⟨e, he⟩
    have hfix : ∀ g, γ g (p e) = p e := by
      intro g
      have := congrArg p (he g)
      simp only [map_mul, map_inv, hp1, hβγ, mul_one] at this
      exact (mul_inv_eq_one.1 this.symm).symm
    obtain ⟨e', he', hfix'⟩ := hlift _ hfix
    obtain ⟨m, hm⟩ : e * e'⁻¹ ∈ i.range := by
      rw [hker, MonoidHom.mem_ker, map_mul, map_inv, he', mul_inv_cancel]
    refine ⟨m, fun g => hi ?_⟩
    rw [he g, map_mul, map_mul, map_inv, hαβ, hm, map_mul, map_inv, hfix']
    simp only [mul_inv_rev, inv_inv]
    rw [mul_mul_mul_comm, mul_assoc, mul_assoc]
    simp [mul_comm, mul_left_comm, mul_assoc]
  · rintro ⟨m, hm⟩
    exact ⟨i m, fun g => by rw [hm g, map_mul, map_mul, map_inv, hαβ]⟩
