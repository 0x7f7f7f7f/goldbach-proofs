import Mathlib

theorem Conjectures.LanglandsBridges.DanusRestoredEdgeTensorKernel : (by
  classical
  exact
    ∀ (k V A B : Type) [Field k] [AddCommGroup V] [Module k V]
      [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
      (P : Module.End k V) (r : A →ₗ[k] B), P * P = P →
      LinearMap.ker (TensorProduct.map P r) =
        LinearMap.range (TensorProduct.map (1-P) (LinearMap.id : A →ₗ[k] A)) ⊔
        LinearMap.range (TensorProduct.map (LinearMap.id : V →ₗ[k] V)
          (LinearMap.ker r).subtype)) := by
  classical
  intro k V A B _ _ _ _ _ _ _ P r hp
  have hz : P.comp (1-P) = 0 := by
    change P*(1-P) = 0
    rw [mul_sub,mul_one,hp,sub_self]
  have hr : r.comp (LinearMap.ker r).subtype = 0 := by
    ext z
    exact z.property
  apply le_antisymm
  · intro x hx
    change TensorProduct.map P r x = 0 at hx
    apply Submodule.mem_sup.mpr
    refine ⟨_, ⟨x,rfl⟩, TensorProduct.map P (LinearMap.id : A →ₗ[k] A) x, ?_, ?_⟩
    · apply (Module.Flat.lTensor_exact V r.exact_subtype_ker_map _).mp
      change TensorProduct.map LinearMap.id r (TensorProduct.map P LinearMap.id x) = 0
      simpa only [TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id] using hx
    · change ((LinearMap.id - P).rTensor A) x + P.rTensor A x = x
      rw [LinearMap.rTensor_sub, LinearMap.sub_apply, sub_add_cancel, LinearMap.rTensor_id_apply]
  · apply sup_le
    · rintro _ ⟨x,rfl⟩
      rw [LinearMap.mem_ker, TensorProduct.map_map, hz, TensorProduct.map_zero_left, LinearMap.zero_apply]
    · rintro _ ⟨x,rfl⟩
      rw [LinearMap.mem_ker, TensorProduct.map_map, hr, TensorProduct.map_zero_right, LinearMap.zero_apply]
