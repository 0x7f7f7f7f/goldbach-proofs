import Mathlib

theorem Conjectures.GeneralizedRamanujan.TraceImpliesSemisimple : (by
  classical
  exact ∀ (Γ V : Type) [Group Γ] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ρ : Representation ℂ Γ V),
    (∀ X : Module.End ℂ V, X ∈ Submodule.span ℂ (Set.range ρ) →
      (∀ g : Γ, LinearMap.trace ℂ V (X * ρ g) = 0) → X = 0) →
    ρ.IsSemisimpleRepresentation) := by
  classical
  intro Γ V _ _ _ _ ρ h
  let S := ρ.asAlgebraHom.range
  let f : MonoidAlgebra ℂ Γ →+* S := ρ.asAlgebraHom.rangeRestrict.toRingHom
  have fs : Function.Surjective f := ρ.asAlgebraHom.rangeRestrict_surjective
  have hfin : Module.Finite ℂ S := Module.Finite.of_injective S.val.toLinearMap
    (fun _ _ he => Subtype.ext he)
  have hart : IsArtinianRing S := IsArtinianRing.of_finite ℂ S
  have hs : IsSemisimpleRing S := by
    apply IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr
    apply le_bot_iff.mp
    intro X hX
    change X = 0
    apply Subtype.ext
    apply h X.val
    · clear hX
      obtain ⟨x, rfl⟩ := fs X
      change ρ.asAlgebraHom x ∈ Submodule.span ℂ (Set.range ρ)
      induction x using MonoidAlgebra.induction_linear with
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | single g r =>
        rw [ρ.asAlgebraHom_single]
        exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_range_self g))
    intro g
    let Y := f (MonoidAlgebra.single g 1)
    have hY : Y.val = ρ g := ρ.asAlgebraHom_single_one g
    have hnil : IsNilpotent (X * Y) := by
      obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson S
      have hpow := Ideal.pow_mem_pow ((Ring.jacobson S).mul_mem_right Y hX) n
      rw [hn] at hpow
      exact ⟨n, hpow⟩
    have hm : IsNilpotent (X.val * ρ g) := by
      rw [← hY]
      exact hnil.map S.val
    exact (LinearMap.isNilpotent_trace_of_isNilpotent hm).eq_zero
  apply (ρ.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule).mpr
  letI : Module S V := Module.compHom V S.val.toRingHom
  have : RingHomSurjective f := ⟨fs⟩
  let e : ρ.asModule →ₛₗ[f] V :=
    { ρ.asModuleEquiv.toLinearMap.toAddMonoidHom with map_smul' := fun _ _ => rfl }
  exact (e.isSemisimpleModule_iff_of_bijective ρ.asModuleEquiv.bijective).mpr inferInstance
