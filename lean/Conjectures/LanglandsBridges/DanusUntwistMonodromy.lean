import Mathlib.RepresentationTheory.Basic

theorem Conjectures.LanglandsBridges.DanusUntwistMonodromy : (by
  classical
  exact
    ∀ (k Z V : Type) [Field k] [Group Z] [AddCommGroup V] [Module k V]
      (ρ : Representation k Z V),
      ∃ e : (Z → V) ≃ₗ[k] (Z → V),
        (∀ f z, e f z = ρ z⁻¹ (f z)) ∧
        (∀ f z, e.symm f z = ρ z (f z)) ∧
        (∀ (g : Z) (f : Z → V) z, e (fun y => ρ g (f (g⁻¹ * y))) z = e f (g⁻¹ * z)) ∧
        (∀ (u : Module.End k V), (∀ g, Commute u (ρ g)) →
          ∀ (f : Z → V) z, e (fun y => u (f y)) z = u (e f z))) := by
  classical
  intro k Z V _ _ _ _ ρ
  let e : (Z → V) ≃ₗ[k] (Z → V) :=
    { toFun := fun f z => ρ z⁻¹ (f z)
      invFun := fun f z => ρ z (f z)
      map_add' := fun f1 f2 => by
        ext z
        exact map_add (ρ z⁻¹) (f1 z) (f2 z)
      map_smul' := fun r f => by
        ext z
        exact map_smul (ρ z⁻¹) r (f z)
      left_inv := fun f => by
        ext z
        show ρ z (ρ z⁻¹ (f z)) = f z
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
        rfl
      right_inv := fun f => by
        ext z
        show ρ z⁻¹ (ρ z (f z)) = f z
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
        rfl }
  refine ⟨e, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
  · intro g f z
    show ρ z⁻¹ (ρ g (f (g⁻¹ * z))) = ρ (g⁻¹ * z)⁻¹ (f (g⁻¹ * z))
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_rev, inv_inv]
  · intro u hcomm f z
    show ρ z⁻¹ (u (f z)) = u (ρ z⁻¹ (f z))
    have hc := LinearMap.congr_fun (hcomm z⁻¹).eq (f z)
    simp only [mul_apply_eq_comp] at hc
    exact hc.symm
