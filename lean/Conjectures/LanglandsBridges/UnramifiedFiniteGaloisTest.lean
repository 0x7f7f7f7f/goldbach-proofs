import Mathlib

theorem Conjectures.LanglandsBridges.UnramifiedFiniteGaloisTest : (by
  classical
  exact
    ∀ (F I : Type) [Field F] (V : I → ValuationSubring (AlgebraicClosure F)),
      let G := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F
      let S := {g : G | ∃ i, ∀ x ∈ V i, (V i).valuation (g x - x) < 1}
      let N := (Subgroup.normalClosure S).topologicalClosure
      ∀ g : G, Iff (g ∈ N)
        (∀ E : IntermediateField F (AlgebraicClosure F), FiniteDimensional F E → IsGalois F E →
          (∀ a ∈ S, ∀ x ∈ E, a x = x) → ∀ x ∈ E, g x = x)) := by
  classical
  intro F I _ V G S N g
  let Ω := AlgebraicClosure F
  let N0 : Subgroup G := Subgroup.normalClosure S
  have hSN : S ⊆ N0 := Subgroup.subset_normalClosure
  have hN0 : N0.Normal := Subgroup.normalClosure_normal
  constructor
  · intro hg E _ _ hE x hx
    have h1 : N0 ≤ E.fixingSubgroup := by
      have : E.fixingSubgroup.Normal := by
        refine ⟨fun a ha τ => (IntermediateField.mem_fixingSubgroup_iff E _).2 fun z hz => ?_⟩
        have hz' : τ.symm z ∈ E := by
          have h := AlgEquiv.restrictNormalHom_apply E τ.symm ⟨z, hz⟩
          exact h ▸ Subtype.property _
        change τ (a (τ.symm z)) = z
        rw [(IntermediateField.mem_fixingSubgroup_iff E a).1 ha _ hz', AlgEquiv.apply_symm_apply]
      refine Subgroup.normalClosure_le_normal fun a ha => ?_
      exact (IntermediateField.mem_fixingSubgroup_iff E a).2 (hE a ha)
    have h2 : N ≤ E.fixingSubgroup := Subgroup.topologicalClosure_minimal _ h1 E.fixingSubgroup_isClosed
    exact (IntermediateField.mem_fixingSubgroup_iff E g).1 (h2 hg) x hx
  · intro hg
    have hfix : ∀ x : Ω, (∀ n ∈ N0, n x = x) → g x = x := by
      intro x hx
      obtain ⟨q, hq⟩ := ExpChar.exists (separableClosure F Ω)
      have : ExpChar Ω q := expChar_of_injective_algebraMap (algebraMap (separableClosure F Ω) Ω).injective q
      obtain ⟨n, ⟨y, hy⟩⟩ := IsPurelyInseparable.pow_mem (separableClosure F Ω) q x
      have hys : IsSeparable F y.val := mem_separableClosure_iff.1 y.2
      have hyL : ∀ n ∈ N0, n y.val = y.val := by
        intro a ha
        have hy' : y.val = x ^ q ^ n := hy
        rw [hy', map_pow, hx a ha]
      let p := minpoly F y.val
      have hsplit : (p.map (algebraMap F Ω)).Splits := IsAlgClosed.splits _
      let E := IntermediateField.adjoin F (p.rootSet Ω)
      have hsf : p.IsSplittingField F E := IntermediateField.adjoin_rootSet_isSplittingField hsplit
      have hfd : FiniteDimensional F E := Polynomial.IsSplittingField.finiteDimensional E p
      have hgal : IsGalois F E := IsGalois.of_separable_splitting_field hys
      have hyint : IsIntegral F y.val := Algebra.IsIntegral.isIntegral _
      have hEL : E ≤ IntermediateField.fixedField N0 := by
        refine IntermediateField.adjoin_le_iff.2 fun z hz => ?_
        have hz' := (Polynomial.mem_rootSet.1 hz).2
        obtain ⟨τ, hτ⟩ := minpoly.exists_algEquiv_of_root hyint.isAlgebraic hz'
        refine (IntermediateField.mem_fixedField_iff _ _).2 fun a ha => ?_
        have h := hyL _ (hN0.conj_mem a ha τ)
        rw [← hτ] at h
        change τ (a (τ.symm (τ z))) = τ z at h
        rw [AlgEquiv.symm_apply_apply] at h
        exact τ.injective h
      have h := hg E hfd hgal (fun a ha x hx => (IntermediateField.mem_fixedField_iff _ _).1 (hEL hx) a (hSN ha)) y.val
        (IntermediateField.subset_adjoin F _ (Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero hyint, minpoly.aeval F _⟩))
      have hy' : y.val = x ^ q ^ n := hy
      rw [hy', map_pow] at h
      exact iterateFrobenius_inj Ω q n h
    change g ∈ closure (N0 : Set G)
    rw [mem_closure_iff_nhds]
    intro t ht
    have ht1 : {u : G | g * u ∈ t} ∈ nhds (1 : G) := by
      refine (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds ?_
      change t ∈ nhds (g * 1)
      rwa [mul_one]
    obtain ⟨E, hEf, hEn, hE⟩ := (krullTopology_mem_nhds_one_iff_of_normal F Ω _).1 ht1
    let H := N0.map (AlgEquiv.restrictNormalHom (F := F) (K₁ := Ω) E)
    have hr : ∀ (a : G) (z : E), ((AlgEquiv.restrictNormalHom E a) z : Ω) = a z := fun a z =>
      AlgEquiv.restrictNormalHom_apply E a z
    have hgH : AlgEquiv.restrictNormalHom E g ∈ H := by
      rw [← IntermediateField.fixingSubgroup_fixedField H, IntermediateField.mem_fixingSubgroup_iff]
      intro z hz
      refine Subtype.ext ?_
      rw [hr]
      refine hfix _ fun a ha => ?_
      rw [← hr]
      exact congrArg Subtype.val ((IntermediateField.mem_fixedField_iff _ _).1 hz _ ⟨a, ha, rfl⟩)
    obtain ⟨h, hh, hhg⟩ := hgH
    refine ⟨h, ?_, hh⟩
    have : g⁻¹ * h ∈ E.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro z hz
      change g.symm (h z) = z
      rw [AlgEquiv.symm_apply_eq, ← hr h ⟨z, hz⟩, ← hr g ⟨z, hz⟩, hhg]
    have h3 := hE this
    change g * (g⁻¹ * h) ∈ t at h3
    rwa [mul_inv_cancel_left] at h3
