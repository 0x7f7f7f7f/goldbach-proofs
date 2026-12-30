import Mathlib

theorem Conjectures.LanglandsBridges.DanusObstructionContractionBound : (by
  classical
  exact
    ∀ (k U V : Type) [Field k] [AddCommGroup U] [Module k U] [FiniteDimensional k U]
      [AddCommGroup V] [Module k V] [FiniteDimensional k V] (z : TensorProduct k U V),
      (∀ q : V →ₗ[k] k, TensorProduct.map (LinearMap.id : U →ₗ[k] U) q z = 0 → q = 0) →
      ∃ f : (U →ₗ[k] k) →ₗ[k] V,
        Function.Surjective f ∧ Module.finrank k V ≤ Module.finrank k U ∧
        ∀ l, f l = TensorProduct.rid k V
          (TensorProduct.map (LinearMap.id : V →ₗ[k] V) l (TensorProduct.comm k U V z))) := by
  intro k U V _ _ _ _ _ _ _ z hz
  let f : (U →ₗ[k] k) →ₗ[k] V :=
    { toFun := fun l => TensorProduct.rid k V
        (TensorProduct.map (LinearMap.id : V →ₗ[k] V) l (TensorProduct.comm k U V z))
      map_add' := by
        intro l m
        rw [TensorProduct.map_add_right, LinearMap.add_apply, map_add]
      map_smul' := by
        intro a l
        rw [TensorProduct.map_smul_right, LinearMap.smul_apply, map_smul, RingHom.id_apply] }
  have pair (t : TensorProduct k U V) (l : U →ₗ[k] k) (q : V →ₗ[k] k) :
      l (TensorProduct.rid k U (TensorProduct.map (LinearMap.id : U →ₗ[k] U) q t)) =
      q (TensorProduct.rid k V
        (TensorProduct.map (LinearMap.id : V →ₗ[k] V) l (TensorProduct.comm k U V t))) := by
    induction t using TensorProduct.inductionOn with
    | tmul u v => simp [mul_comm]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hf : Function.Surjective f := by
    rw [← LinearMap.dualMap_injective_iff, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro q hq
    apply hz q
    apply (TensorProduct.rid k U).injective
    rw [map_zero, ← Module.forall_dual_apply_eq_zero_iff k]
    intro l
    rw [pair]
    exact LinearMap.congr_fun hq l
  refine ⟨f, hf, ?_, fun _ => rfl⟩
  exact (LinearMap.finrank_le_finrank_of_surjective hf).trans_eq
    (Subspace.dual_finrank_eq (K := k) (V := U))
