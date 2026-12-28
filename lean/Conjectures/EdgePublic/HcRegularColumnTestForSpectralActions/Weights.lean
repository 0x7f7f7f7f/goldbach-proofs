import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Col

private theorem separate {S V : Type} [Group S] [AddCommGroup V] [Module ℂ V]
    (Z : Subgroup S) (ρ : S →* (V ≃ₗ[ℂ] V)) (T : Submodule ℂ V)
    (hT : ∀ g, ∀ x ∈ T, ρ g x ∈ T)
    (W : (Z →* ℂˣ) → Submodule ℂ V)
    (hw : ∀ χ, ∀ x ∈ W χ, ∀ z : Z, ρ z.val x = (χ z : ℂ) • x)
    (F : Finset (Z →* ℂˣ)) (χ : Z →* ℂˣ) :
    ∃ P : V →ₗ[ℂ] V, (∀ x ∈ W χ, P x = x) ∧ (∀ x ∈ T, P x ∈ T) ∧
      ∀ ψ ∈ F, ψ ≠ χ → ∀ x ∈ W ψ, P x = 0 := by
  induction F using Finset.induction_on with
  | empty => exact ⟨LinearMap.id, fun _ _ => rfl, fun _ h => h, by simp⟩
  | @insert ψ F _ ih =>
    obtain ⟨P, hp, ht, hk⟩ := ih
    by_cases h : ψ = χ
    · subst ψ
      exact ⟨P, hp, ht, fun θ hθ hn => hk θ ((mem_insert.mp hθ).resolve_left hn) hn⟩
    have hd : ∃ z : Z, (χ z : ℂ) ≠ (ψ z : ℂ) := by
      by_contra! he
      exact h (MonoidHom.ext fun z => Units.ext (he z).symm)
    obtain ⟨z,hz⟩ := hd
    let D : V →ₗ[ℂ] V := (ρ z.val).toLinearMap - (ψ z : ℂ) • LinearMap.id
    have hD (θ) (x) (hx : x ∈ W θ) : D x = ((θ z : ℂ) - (ψ z : ℂ)) • x := by
      change ρ z.val x - (ψ z : ℂ) • x = _
      rw [hw θ x hx, sub_smul]
    refine ⟨((χ z : ℂ) - (ψ z : ℂ))⁻¹ • P.comp D, ?_, ?_, ?_⟩
    · intro x hx
      rw [LinearMap.smul_apply, LinearMap.comp_apply, hD χ x hx, map_smul,
        hp x hx, inv_smul_smul₀ (sub_ne_zero.mpr hz)]
    · intro x hx
      exact T.smul_mem _ (ht _ (T.sub_mem (hT _ x hx) (T.smul_mem (ψ z : ℂ) hx)))
    · intro θ hθ hn x hx
      rw [LinearMap.smul_apply, LinearMap.comp_apply, hD θ x hx, map_smul]
      rcases mem_insert.mp hθ with rfl | hθ
      · simp
      · rw [hk θ hθ hn x hx, smul_zero, smul_zero]

private def actOn {S V : Type} [Group S] [AddCommGroup V] [Module ℂ V]
    (ρ : S →* (V ≃ₗ[ℂ] V)) (W : Submodule ℂ V)
    (hw : ∀ g, ∀ x ∈ W, ρ g x ∈ W) : S →* (W ≃ₗ[ℂ] W) where
  toFun g :=
    { toFun := fun x => ⟨ρ g x, hw g x x.property⟩
      invFun := fun x => ⟨ρ g⁻¹ x, hw _ x x.property⟩
      left_inv := fun x => Subtype.ext (show ρ g⁻¹ (ρ g x) = x.val by
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl)
      right_inv := fun x => Subtype.ext (show ρ g (ρ g⁻¹ x) = x.val by
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl)
      map_add' := fun x y => Subtype.ext (map_add (ρ g) x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul (ρ g) c x.val) }
  map_one' := by
    ext x
    change ρ 1 x = x.val
    rw [map_one]
    rfl
  map_mul' := by
    intro g h
    ext x
    change ρ (g*h) x = ρ g (ρ h x)
    rw [map_mul]
    rfl

theorem weights : ∀ (S Q : Type) [Group S] [Group Q] [Fintype Q]
      (Z : Subgroup S) (π : S →* Q),
      Z ≤ Subgroup.center S → π.ker = Z → Function.Surjective π →
(      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : S →* (V ≃ₗ[ℂ] V)) (T : Submodule ℂ V),
        (∀ g, ∀ x ∈ T, ρ g x ∈ T) →
        (∀ z : Z, ∃ a : ℂ, ∀ x, ρ z.val x = a • x) →
        ∀ (P : V →ₗ[ℂ] V) (s : Q → S),
          (∀ x, P x ∈ T) → (∀ x ∈ T, P x = x) → (∀ q, π (s q) = q) →
          let A := fun x => (Fintype.card Q : ℂ)⁻¹ •
            ∑ q : Q, ρ (s q) (P (ρ (s q)⁻¹ x))
          (∀ x, A x ∈ T) ∧ (∀ x ∈ T, A x = x) ∧
          (∀ g x, A (ρ g x) = ρ g (A x)) ∧
          ∃ B : Submodule ℂ V, IsCompl T B ∧ ∀ g, ∀ x ∈ B, ρ g x ∈ B) →
      (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : S →* (V ≃ₗ[ℂ] V)) (T : Submodule ℂ V),
        let wt := fun χ : Z →* ℂˣ =>
          ⨅ z : Z, LinearMap.ker ((ρ z.val).toLinearMap-(χ z : ℂ) • LinearMap.id)
        (⨆ χ, wt χ) = ⊤ →
        (∀ g, ∀ x ∈ T, ρ g x ∈ T) →
        Set.Finite {χ | wt χ ≠ ⊥} ∧
        (∀ χ g, ∀ x ∈ wt χ, ρ g x ∈ wt χ) ∧
        (⨆ χ, T ⊓ wt χ) = T ∧
        (∀ χ, Disjoint (wt χ) (⨆ ψ, ⨆ (_ : ψ ≠ χ), wt ψ)) ∧
        ∃ B : Submodule ℂ V, IsCompl T B ∧ ∀ g, ∀ x ∈ B, ρ g x ∈ B) := by
  intro S Q _ _ _ Z π hc _ hs avg V _ _ _ ρ T wt htop hT
  have hw (χ) (x) : x ∈ wt χ ↔ ∀ z : Z, ρ z.val x = (χ z : ℂ) • x := by
    simp only [wt, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearEquiv.coe_coe, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  have stable (χ) (g : S) (x) (hx : x ∈ wt χ) : ρ g x ∈ wt χ := by
    apply (hw _ _).mpr
    intro z
    rw [← mul_apply_eq_comp, ← map_mul, ← Subgroup.mem_center_iff.mp (hc z.property) g,
      map_mul, mul_apply_eq_comp, (hw _ _).mp hx z, map_smul]
  obtain ⟨F, hF⟩ := (isCompactElement_iff_exists_le_iSup_of_le_iSup _).mp
    ((Submodule.fg_iff_compact (⊤ : Submodule ℂ V)).mp Module.Finite.fg_top)
    _ wt htop.ge
  choose P fixP keep kill using separate Z ρ T hT wt (fun χ x => (hw χ x).mp) F
  have support (χ) (hχ : χ ∉ F) : wt χ = ⊥ := by
    have h : ⊤ ≤ LinearMap.ker (P χ) := hF.trans (Finset.sup_le fun ψ hψ x hx =>
      LinearMap.mem_ker.mpr (kill χ ψ hψ (by rintro rfl; contradiction) x hx))
    apply eq_bot_iff.mpr
    intro x hx
    exact (Submodule.mem_bot ℂ).mpr ((fixP χ x hx).symm.trans
      (LinearMap.mem_ker.mp (h (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ V)))))
  have vanish (χ ψ) (hn : ψ ≠ χ) (x) (hx : x ∈ wt ψ) : P χ x = 0 := by
    by_cases hm : ψ ∈ F
    · exact kill χ ψ hm hn x hx
    · rw [support ψ hm, Submodule.mem_bot] at hx
      rw [hx, map_zero]
  have image (χ) (x : V) : P χ x ∈ wt χ := by
    have h : ⊤ ≤ (wt χ).comap (P χ) := by
      refine hF.trans (Finset.sup_le ?_)
      intro ψ _ y hy
      rw [Submodule.mem_comap]
      by_cases e : ψ = χ
      · subst ψ
        rwa [fixP χ y hy]
      · rw [vanish χ ψ e y hy]
        exact (wt χ).zero_mem
    exact h (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ V))
  have total (x : V) : ∑ χ ∈ F, P χ x = x := by
    have h : ⊤ ≤ LinearMap.ker ((∑ χ ∈ F, P χ) - LinearMap.id) := by
      refine hF.trans (Finset.sup_le ?_)
      intro ψ hψ y hy
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.sum_apply,
        LinearMap.id_apply, sub_eq_zero, Finset.sum_eq_single_of_mem ψ hψ]
      · exact fixP ψ y hy
      · exact fun χ _ hn => vanish χ ψ (Ne.symm hn) y hy
    have he := LinearMap.mem_ker.mp (h (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ V)))
    rwa [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.id_apply, sub_eq_zero] at he
  refine ⟨F.finite_toSet.subset ?_, stable, ?_, ?_, ?_⟩
  · intro χ hχ
    exact by_contra fun hn => hχ (support χ hn)
  · refine le_antisymm (iSup_le fun _ => inf_le_left) ?_
    intro x hx
    rw [← total x]
    exact Submodule.sum_mem _ fun χ _ => Submodule.mem_iSup_of_mem χ
      (Submodule.mem_inf.mpr ⟨keep χ x hx, image χ x⟩)
  · intro χ
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    have h : (⨆ ψ, ⨆ (_ : ψ ≠ χ), wt ψ) ≤ LinearMap.ker (P χ) :=
      iSup_le fun ψ => iSup_le fun hn y hy' => LinearMap.mem_ker.mpr (vanish χ ψ hn y hy')
    exact (fixP χ x hx).symm.trans (LinearMap.mem_ker.mp (h hy))
  · obtain ⟨s, hsec⟩ := hs.hasRightInverse
    have localC (χ) : ∃ B : Submodule ℂ V, B ≤ wt χ ∧ Disjoint T B ∧
        wt χ ≤ T ⊔ B ∧ ∀ g, ∀ x ∈ B, ρ g x ∈ B := by
      let W := wt χ
      let D := T.comap W.subtype
      let r := actOn ρ W (stable χ)
      have hinv (g : S) (x) (hx : x ∈ D) : r g x ∈ D := hT g x.val hx
      have hsc (z : Z) : ∃ a : ℂ, ∀ x, r z.val x = a • x :=
        ⟨χ z, fun x => Subtype.ext ((hw χ x.val).mp x.property z)⟩
      obtain ⟨E,hE⟩ := D.exists_isCompl
      obtain ⟨B,hB,hg⟩ := (avg W r D hinv hsc (D.projection E hE) s
        (Submodule.projection_apply_mem hE)
        (fun _ hx => Submodule.projection_apply_of_mem_left hE hx) hsec).2.2.2
      refine ⟨B.map W.subtype, ?_, Submodule.disjoint_def.mpr ?_, ?_, ?_⟩
      · rintro _ ⟨x, _, rfl⟩
        exact x.property
      · rintro _ hx ⟨x, hxb, rfl⟩
        rw [Submodule.disjoint_def.mp hB.disjoint x hx hxb, map_zero]
      · intro x hx
        have hd : (⟨x,hx⟩ : W) ∈ D ⊔ B := by rw [hB.sup_eq_top]; exact Submodule.mem_top
        obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hd
        exact Submodule.mem_sup.mpr ⟨u.val, hu, v.val, ⟨v,hv,rfl⟩, congrArg Subtype.val he⟩
      · rintro g _ ⟨x, hx, rfl⟩
        exact ⟨r g x, hg g x hx, rfl⟩
    choose B hB hd hcov hinv using localC
    refine ⟨⨆ χ, B χ, ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr ?_⟩, ?_⟩
    · intro x hx hy
      rw [← total x]
      refine Finset.sum_eq_zero fun χ _ => Submodule.disjoint_def.mp (hd χ) _ (keep χ x hx) ?_
      have h : (⨆ ψ, B ψ) ≤ (B χ).comap (P χ) := by
        refine iSup_le ?_
        intro ψ y hy'
        rw [Submodule.mem_comap]
        by_cases e : ψ = χ
        · subst ψ
          rwa [fixP χ y (hB χ hy')]
        · rw [vanish χ ψ e y (hB ψ hy')]
          exact (B χ).zero_mem
      exact h hy
    · apply top_unique
      exact htop.ge.trans (iSup_le fun χ => (hcov χ).trans
        (sup_le_sup_left (le_iSup B χ) T))
    · intro g x hx
      refine Submodule.iSup_induction B (motive := fun y => ρ g y ∈ ⨆ χ, B χ) hx
        (fun χ y hy => Submodule.mem_iSup_of_mem χ (hinv χ g y hy)) ?_ ?_
      · rw [map_zero]; exact zero_mem _
      · intro y z hy hz
        rw [map_add]; exact add_mem hy hz

end Col
