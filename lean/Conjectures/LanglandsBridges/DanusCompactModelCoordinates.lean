import Mathlib

theorem Conjectures.LanglandsBridges.DanusCompactModelCoordinates : (by
  classical
  exact
    ∀ (G V I : Type) [Group G] [AddCommGroup V] [Module ℂ V] [Fintype I]
      (P K : Subgroup G) (r : I → G) (τ : Representation ℂ (↥P) V)
      (W : Submodule ℂ (G → V))
      (U : I → Submodule ℂ V) [∀ i, FiniteDimensional ℂ (U i)],
      (∀ g, ∃ i, ∃ p : ↥P, ∃ k : ↥K, g = p.val * r i * k.val) →
      (∀ i j (p : ↥P) (k : ↥K), p.val * r i * k.val = r j → i = j) →
      (∀ s, s ∈ W ↔ ∀ (p : ↥P) g (k : ↥K), s (p.val * g * k.val) = τ p (s g)) →
      (∀ i v, v ∈ U i ↔ (∀ p : ↥P, (r i)⁻¹ * p.val * r i ∈ K → τ p v = v)) →
      (∃ e : W ≃ₗ[ℂ] (∀ i, U i), ∀ s i, (e s i).val = s.val (r i)) ∧
      FiniteDimensional ℂ W ∧
      Module.finrank ℂ W = ∑ i, Module.finrank ℂ (U i)) := by
  intro G V I _ _ _ _ P K r τ W U _ hcov huniq hW hU
  let e₀ : W →ₗ[ℂ] (∀ i, U i) :=
    { toFun := fun s i =>
        ⟨s.val (r i), by
          rw [hU]
          intro p hpk
          let k : ↥K := ⟨(r i)⁻¹ * p.val * r i, hpk⟩
          have hs := (hW s.val).mp s.property
          have h1 : s.val (p.val * r i * (1 : ↥K).val) = τ p (s.val (r i)) := hs p (r i) 1
          have h2 : s.val ((1 : ↥P).val * r i * k.val) = τ 1 (s.val (r i)) := hs 1 (r i) k
          have heq : p.val * r i * (1 : ↥K).val = (1 : ↥P).val * r i * k.val := by
            change p.val * r i * 1 = 1 * r i * ((r i)⁻¹ * p.val * r i)
            group
          rw [← h1, heq, h2]
          simp⟩
      map_add' := fun _ _ => by ext i; rfl
      map_smul' := fun _ _ => by ext i; rfl }
  have hinj : Function.Injective e₀ := by
    intro s₁ s₂ h
    apply Subtype.ext
    funext g
    rcases hcov g with ⟨i, p, k, rfl⟩
    rw [(hW s₁.val).mp s₁.property p (r i) k, (hW s₂.val).mp s₂.property p (r i) k]
    have hi : s₁.val (r i) = s₂.val (r i) := congrArg Subtype.val (congrFun h i)
    rw [hi]
  have hsurj : Function.Surjective e₀ := by
    intro u
    let s : G → V := fun g =>
      τ (hcov g).choose_spec.choose (u (hcov g).choose).val
    have hs_eq : ∀ g i (p : ↥P) (k : ↥K), g = p.val * r i * k.val → s g = τ p (u i).val := by
      intro g i₂ p₂ k₂ hg₂
      let i₁ := (hcov g).choose
      let p₁ := (hcov g).choose_spec.choose
      let k₁ := (hcov g).choose_spec.choose_spec.choose
      have hg₁ : g = p₁.val * r i₁ * k₁.val := (hcov g).choose_spec.choose_spec.choose_spec
      have hcomb : (p₂⁻¹ * p₁).val * r i₁ * (k₁ * k₂⁻¹).val = r i₂ := by
        change (p₂.val⁻¹ * p₁.val) * r i₁ * (k₁.val * k₂.val⁻¹) = r i₂
        have heq : p₁.val * r i₁ * k₁.val = p₂.val * r i₂ * k₂.val := hg₁.symm.trans hg₂
        calc (p₂.val⁻¹ * p₁.val) * r i₁ * (k₁.val * k₂.val⁻¹)
            = p₂.val⁻¹ * (p₁.val * r i₁ * k₁.val) * k₂.val⁻¹ := by group
          _ = p₂.val⁻¹ * (p₂.val * r i₂ * k₂.val) * k₂.val⁻¹ := by rw [heq]
          _ = r i₂ := by group
      have hi : i₁ = i₂ := huniq i₁ i₂ (p₂⁻¹ * p₁) (k₁ * k₂⁻¹) hcomb
      subst hi
      have hpk : (r i₁)⁻¹ * (p₂⁻¹ * p₁).val * r i₁ ∈ K := by
        have hmem : (r i₁)⁻¹ * (p₂⁻¹ * p₁).val * r i₁ = (k₂ * k₁⁻¹).val := by
          change (r i₁)⁻¹ * (p₂.val⁻¹ * p₁.val) * r i₁ = k₂.val * k₁.val⁻¹
          have hcomb' : (p₂.val⁻¹ * p₁.val) * r i₁ * (k₁.val * k₂.val⁻¹) = r i₁ := hcomb
          have hstep : (p₂.val⁻¹ * p₁.val) * r i₁ = r i₁ * (k₂.val * k₁.val⁻¹) := by
            calc (p₂.val⁻¹ * p₁.val) * r i₁
                = ((p₂.val⁻¹ * p₁.val) * r i₁ * (k₁.val * k₂.val⁻¹)) * (k₂.val * k₁.val⁻¹) := by
                  group
              _ = r i₁ * (k₂.val * k₁.val⁻¹) := by rw [hcomb']
          calc (r i₁)⁻¹ * (p₂.val⁻¹ * p₁.val) * r i₁
              = (r i₁)⁻¹ * ((p₂.val⁻¹ * p₁.val) * r i₁) := by group
            _ = (r i₁)⁻¹ * (r i₁ * (k₂.val * k₁.val⁻¹)) := by rw [hstep]
            _ = k₂.val * k₁.val⁻¹ := by group
        rw [hmem]
        exact (k₂ * k₁⁻¹).property
      have hfix : τ (p₂⁻¹ * p₁) (u i₁).val = (u i₁).val :=
        (hU i₁ (u i₁).val).mp (u i₁).property (p₂⁻¹ * p₁) hpk
      change τ p₁ (u i₁).val = τ p₂ (u i₁).val
      calc τ p₁ (u i₁).val
          = τ (p₂ * (p₂⁻¹ * p₁)) (u i₁).val := by rw [mul_inv_cancel_left]
        _ = τ p₂ (τ (p₂⁻¹ * p₁) (u i₁).val) := by rw [map_mul]; rfl
        _ = τ p₂ (u i₁).val := by rw [hfix]
    have hs_mem : s ∈ W := by
      rw [hW]
      intro p g k
      rcases hcov g with ⟨i, p₀, k₀, rfl⟩
      rw [hs_eq (p.val * (p₀.val * r i * k₀.val) * k.val) i (p * p₀) (k₀ * k) (by
            change p.val * (p₀.val * r i * k₀.val) * k.val =
              (p.val * p₀.val) * r i * (k₀.val * k.val)
            group)]
      rw [hs_eq (p₀.val * r i * k₀.val) i p₀ k₀ rfl]
      rw [map_mul]; rfl
    refine ⟨⟨s, hs_mem⟩, ?_⟩
    ext i
    exact (hs_eq (r i) i 1 1 (by simp)).trans (by simp)
  let e : W ≃ₗ[ℂ] (∀ i, U i) := LinearEquiv.ofBijective e₀ ⟨hinj, hsurj⟩
  have hfin : FiniteDimensional ℂ W := Module.Finite.equiv e.symm
  refine ⟨⟨e, fun _ _ => rfl⟩, hfin, ?_⟩
  rw [e.finrank_eq, Module.finrank_pi_fintype]
