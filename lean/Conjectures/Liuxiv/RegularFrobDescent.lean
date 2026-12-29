import Mathlib

theorem Conjectures.Liuxiv.RegularFrobDescent : (∀ (K G D V : Type) [Field K] [Group G] [Group D] [Fintype D]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (π : G →* D) (ρ : Representation K G V) (σ : MulAut G) (τ : MulAut D)
  (u : Module.End K V) (W : Submodule K (D → V)) (U : Submodule K V),
  Function.Surjective π → (∀ g, π (σ g) = τ (π g)) →
  (∀ g v, u (ρ g v) = ρ (σ g) (u v)) →
  (∀ f, f ∈ W ↔ ∀ g d, f (π g * d) = ρ g (f d)) →
  (∀ v, v ∈ U ↔ ∀ g, π g = 1 → ρ g v = v) →
  ∃ (e : W ≃ₗ[K] U) (A : Module.End K W) (B : Module.End K U),
    (∀ f, (e f).val = f.val 1) ∧ (∀ f d, (A f).val (τ d) = u (f.val d)) ∧
    (∀ v, (B v).val = u v.val) ∧ e.toLinearMap.comp A = B.comp e.toLinearMap ∧
    LinearMap.trace K W A = LinearMap.trace K U B) := by
  intro K G D V _ _ _ _ _ _ _ π ρ σ τ u W U hsurj hπσ huρ hW hU
  let invF : U → D → V := fun v d => ρ (Classical.choose (hsurj d)) v.val
  have hinv_eq : ∀ (v : U) (g₁ g₂ : G), π g₁ = π g₂ → ρ g₁ v.val = ρ g₂ v.val := by
    intro v g₁ g₂ h
    have hk : π (g₂⁻¹ * g₁) = 1 := by simp [h]
    have hv := (hU v.val).1 v.property (g₂⁻¹ * g₁) hk
    calc ρ g₁ v.val = ρ (g₂ * (g₂⁻¹ * g₁)) v.val := by rw [mul_inv_cancel_left]
      _ = ρ g₂ (ρ (g₂⁻¹ * g₁) v.val) := by rw [map_mul]; rfl
      _ = ρ g₂ v.val := by rw [hv]
  have hinv_spec : ∀ (v : U) (g : G), invF v (π g) = ρ g v.val := fun v g =>
    hinv_eq v _ g (Classical.choose_spec (hsurj (π g)))
  have hinv_mem : ∀ v : U, invF v ∈ W := fun v => (hW _).2 fun g d => by
    obtain ⟨h, rfl⟩ := hsurj d
    rw [← map_mul, hinv_spec, hinv_spec, map_mul]
    rfl
  let e : W ≃ₗ[K] U :=
    { toFun := fun f => ⟨f.val 1, (hU _).2 fun g hg => by
        have := (hW f.val).1 f.property g 1
        rw [hg, one_mul] at this
        exact this.symm⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun v => ⟨invF v, hinv_mem v⟩
      left_inv := fun f => Subtype.ext <| funext fun d => by
        obtain ⟨g, rfl⟩ := hsurj d
        change invF ⟨f.val 1, _⟩ (π g) = f.val (π g)
        rw [hinv_spec]
        have := (hW f.val).1 f.property g 1
        rw [mul_one] at this
        exact this.symm
      right_inv := fun v => Subtype.ext <| by
        change invF v 1 = v.val
        rw [← map_one π, hinv_spec, map_one]
        rfl }
  let A : Module.End K W :=
    { toFun := fun f => ⟨fun d => u (f.val (τ.symm d)), (hW _).2 fun g d => by
        have h1 : τ.symm (π g * d) = π (σ.symm g) * τ.symm d := by
          rw [map_mul]
          congr 1
          exact (τ.symm_apply_eq).2 (by rw [← hπσ, σ.apply_symm_apply])
        rw [h1, (hW f.val).1 f.property, huρ, σ.apply_symm_apply]⟩
      map_add' := fun _ _ => Subtype.ext <| funext fun _ => map_add u _ _
      map_smul' := fun c _ => Subtype.ext <| funext fun _ => map_smul u c _ }
  let B : Module.End K U :=
    { toFun := fun v => ⟨u v.val, (hU _).2 fun g hg => by
        have hsg : π (σ.symm g) = 1 := by
          have := hπσ (σ.symm g)
          rw [σ.apply_symm_apply, hg] at this
          exact τ.injective (by rw [← this, map_one])
        have hv := (hU v.val).1 v.property (σ.symm g) hsg
        have := huρ (σ.symm g) v.val
        rw [σ.apply_symm_apply, hv] at this
        exact this.symm⟩
      map_add' := fun _ _ => Subtype.ext <| map_add u _ _
      map_smul' := fun c _ => Subtype.ext <| map_smul u c _ }
  have hcomm : e.toLinearMap.comp A = B.comp e.toLinearMap :=
    LinearMap.ext fun f => Subtype.ext <| by
      change u (f.val (τ.symm 1)) = u (f.val 1)
      rw [map_one]
  refine ⟨e, A, B, fun _ => rfl, fun f d => ?_, fun _ => rfl, hcomm, ?_⟩
  · change u (f.val (τ.symm (τ d))) = u (f.val d)
    rw [τ.symm_apply_apply]
  · have hB : B = e.conj A := LinearMap.ext fun v => by
      change B v = e (A (e.symm v))
      have := LinearMap.congr_fun hcomm (e.symm v)
      simpa using this.symm
    rw [hB, LinearMap.trace_conj']
