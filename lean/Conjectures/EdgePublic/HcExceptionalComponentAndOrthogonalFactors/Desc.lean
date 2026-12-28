import Mathlib

namespace ExFactor
open scoped TensorProduct

theorem desc : ∀ (F L A:Type) [Field F] [Field L] [Algebra F L]
 [FiniteDimensional F L] [IsGalois F L] [CommRing A] [Algebra F A],
 let B := TensorProduct F L A
 let twist := fun s:L ≃ₐ[F] L =>
   TensorProduct.map s.toLinearMap (LinearMap.id:A →ₗ[F] A)
 let incl := (Algebra.TensorProduct.includeRight:A →ₐ[F] B).toRingHom
 ∀ I:Ideal B, (∀ (s:L ≃ₐ[F] L) x,x∈I → twist s x∈I) →
 ∃ U:Ideal A,I=Ideal.map incl U := by
  classical
  intro F L A _ _ _ _ _ _ _ B twist incl I hI
  refine ⟨Ideal.comap incl I, le_antisymm ?_ Ideal.map_comap_le⟩
  intro x hx
  let b := Module.finBasis F L
  obtain ⟨c, hc⟩ := TensorProduct.eq_repr_basis_left b x
  change (∑ j ∈ c.support, b j ⊗ₜ[F] c j) = x at hc
  rw [← hc] at hx ⊢
  apply Ideal.sum_mem
  intro i hi
  have ht : (∑ s : L ≃ₐ[F] L, twist s
      ((b.traceDual i ⊗ₜ[F] (1 : A)) * ∑ j ∈ c.support, b j ⊗ₜ[F] c j)) ∈ I :=
    I.sum_mem fun s _ => hI s _ (I.mul_mem_left _ hx)
  have hu : c i ∈ Ideal.comap incl I := by
    change (1 : L) ⊗ₜ[F] c i ∈ I
    simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_sum,
      twist, TensorProduct.map_tmul, LinearMap.id_apply, AlgEquiv.toLinearMap_apply] at ht
    rw [Finset.sum_comm] at ht
    simp only [← TensorProduct.sum_tmul, ← trace_eq_sum_automorphisms,
      Module.Basis.trace_traceDual_mul, apply_ite (algebraMap F L), map_one, map_zero] at ht
    rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj => by simp [hj])] at ht
    simpa using ht
  have hw := (Ideal.map incl (Ideal.comap incl I)).mul_mem_left (b i ⊗ₜ[F] (1 : A))
    (Ideal.mem_map_of_mem incl hu)
  change (b i ⊗ₜ[F] (1 : A)) * ((1 : L) ⊗ₜ[F] c i) ∈ _ at hw
  simpa only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using hw

end ExFactor
