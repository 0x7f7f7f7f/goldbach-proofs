import Mathlib
open Finset
set_option maxHeartbeats 1600000 in

theorem Conjectures.LanglandsBridges.DanusInvariantTraceDuality : (by
  classical
  exact
    ∀ (k G V W : Type) [Field k] [CharZero k] [Group G] [Fintype G]
      [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      (ρ : Representation k G V) (τ : Representation k G W)
      (B : V ≃ₗ[k] Module.Dual k W) (U : Submodule k V) (T : Submodule k W),
      (∀ g x y, B (ρ g x) (τ g y) = B x y) →
      (∀ x, x ∈ U ↔ ∀ g, ρ g x = x) →
      (∀ y, y ∈ T ↔ ∀ g, τ g y = y) →
      ∃ e : U ≃ₗ[k] Module.Dual k T,
        (∀ x y, e x y = (Fintype.card G : k)⁻¹ * B x.val y.val) ∧
        Module.finrank k U = Module.finrank k T) := by
  classical
  intro k G V W _ _ _ _ _ _ _ _ _ _ ρ τ B U T hb hu ht
  let c : k := Fintype.card G
  have hc : c ≠ 0 := by unfold c; exact_mod_cast Fintype.card_ne_zero
  let p : W →ₗ[k] T := {
    toFun := fun y => ⟨∑ g, τ g y, (ht _).mpr (by
      intro h
      rw [map_sum]
      apply Fintype.sum_equiv (Equiv.mulLeft h)
      intro g
      simp [mul_apply_eq_comp])⟩
    map_add' := by intros; apply Subtype.ext; simp [sum_add_distrib]
    map_smul' := by intros; apply Subtype.ext; simp [smul_sum] }
  let f : U →ₗ[k] Module.Dual k T := {
    toFun := fun x => c⁻¹ • (B x.val).comp T.subtype
    map_add' := by intros; ext; simp [mul_add]
    map_smul' := by intros; ext; simp; ring }
  have ev (x : U) (y : T) : f x y = c⁻¹ * B x.val y.val := rfl
  have key (x : U) (y : W) : f x (p y) = B x.val y := by
    rw [ev]
    change c⁻¹ * B x.val (∑ g, τ g y) = _
    rw [map_sum]
    have h (g : G) : B x.val (τ g y) = B x.val y := by
      simpa [(hu _).mp x.property g] using hb g x.val y
    simp only [h, sum_const, card_univ, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ hc _
  have bij : Function.Bijective f := by
    constructor
    · intro x y e
      apply Subtype.ext
      apply B.injective
      ext z
      rw [← key,← key,e]
    · intro l
      obtain ⟨x,hx⟩ := B.surjective (l.comp p)
      have hux : x ∈ U := by
        apply (hu _).mpr
        intro g
        apply B.injective
        ext y
        let z := τ g⁻¹ y
        have he : τ g z = y := by simp [z,← mul_apply_eq_comp,← map_mul]
        have h : p z = p y := by
          apply Subtype.ext
          change ∑ a, τ a z = ∑ a, τ a y
          apply Fintype.sum_equiv (Equiv.mulRight g⁻¹)
          intro a
          simp [z,mul_apply_eq_comp]
        calc
          _ = B x z := by simpa only [he] using hb g x z
          _ = _ := by simp [hx,h]
      refine ⟨⟨x,hux⟩,?_⟩
      ext y
      rw [ev]
      have hp : p y.val = c • y := by
        apply Subtype.ext
        change ∑ g, τ g y.val = c • y.val
        simp [(ht _).mp y.property,c,Nat.cast_smul_eq_nsmul]
      change c⁻¹ * B x y.val = _
      rw [hx, LinearMap.comp_apply, hp, map_smul, smul_eq_mul, inv_mul_cancel_left₀ hc]
  let e := LinearEquiv.ofBijective f bij
  exact ⟨e,ev,by rw [e.finrank_eq,Subspace.dual_finrank_eq]⟩
