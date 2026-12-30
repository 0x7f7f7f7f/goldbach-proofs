import Mathlib

theorem Conjectures.LanglandsBridges.DanusSocleSubquotientDescent : (∀ (R V W : Type) [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (U H : Submodule R V) (K : Submodule R W) (F : U →ₗ[R] W) (S : Set R),
    Function.Surjective F → (∀ x ∈ H, ∀ a ∈ S, a • x = 0) →
    (∀ y : W, (∀ a ∈ S, a • y = 0) → y ∈ K) →
    ∃ g : U.map H.mkQ →ₗ[R] W ⧸ K, Function.Surjective g ∧
      ∀ x : U, g ⟨H.mkQ x.val, x.val, x.property, rfl⟩ = K.mkQ (F x)) := by
  intro R V W _ _ _ _ _ U H K F S hF hH hK
  let p : U →ₗ[R] U.map H.mkQ :=
    LinearMap.codRestrict (U.map H.mkQ) (H.mkQ.comp U.subtype) (fun x => ⟨x.val, x.property, rfl⟩)
  have hp_surj : Function.Surjective p := by
    intro ⟨y, x, hx, hy⟩
    subst hy
    exact ⟨⟨x, hx⟩, rfl⟩
  let q : U →ₗ[R] W ⧸ K := K.mkQ.comp F
  have hker : LinearMap.ker p ≤ LinearMap.ker q := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have hxH : x.val ∈ H := by
      have h0 : H.mkQ x.val = 0 := congrArg Subtype.val hx
      exact (Submodule.Quotient.mk_eq_zero H).mp h0
    have hFx : F x ∈ K := hK (F x) fun a ha => by
      rw [← map_smul]
      have hax : a • x = 0 := Subtype.ext (hH x.val hxH a ha)
      rw [hax, map_zero]
    exact (Submodule.Quotient.mk_eq_zero K).mpr hFx
  let e := LinearMap.quotKerEquivOfSurjective p hp_surj
  let g : U.map H.mkQ →ₗ[R] W ⧸ K :=
    (Submodule.liftQ (LinearMap.ker p) q hker).comp e.symm.toLinearMap
  have hg_eq : ∀ x : U, g ⟨H.mkQ x.val, x.val, x.property, rfl⟩ = K.mkQ (F x) := by
    intro x
    have hpx : e (Submodule.Quotient.mk x) = ⟨H.mkQ x.val, x.val, x.property, rfl⟩ := rfl
    change Submodule.liftQ (LinearMap.ker p) q hker (e.symm ⟨H.mkQ x.val, x.val, x.property, rfl⟩) = q x
    rw [← hpx, LinearEquiv.symm_apply_apply]
    rfl
  have hg_surj : Function.Surjective g := by
    intro z
    rcases Submodule.Quotient.mk_surjective K z with ⟨w, rfl⟩
    rcases hF w with ⟨x, rfl⟩
    exact ⟨⟨H.mkQ x.val, x.val, x.property, rfl⟩, hg_eq x⟩
  exact ⟨g, hg_surj, hg_eq⟩
