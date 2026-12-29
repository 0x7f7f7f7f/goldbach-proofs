import Mathlib

theorem Conjectures.Liuxiv.SubspaceTensorStabilizer : (∀ (K V I : Type) [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Finite I] (W : I → Submodule K V),
  ∃ H : Subgroup (V ≃ₗ[K] V), ∃ E : Finset (Module.Dual K (Module.End K V)),
    (∀ g, g ∈ H ↔ ∀ i, (W i).map g.toLinearMap = W i) ∧
    (∀ g, g ∈ H ↔ ∀ l ∈ E, l g.toLinearMap = 0) ∧
    ∀ g ∈ H, ∀ i j,
      let U := LinearMap.range (TensorProduct.map (W i).subtype (W j).subtype)
      U.map (TensorProduct.map g.toLinearMap g.toLinearMap) = U ∧
      ∀ T : Module.End K V, (∀ v ∈ W i, g (T (g.symm v)) ∈ W j) ↔
        ∀ v ∈ W i, T v ∈ W j) := by
  intro K V I _ _ _ _ _ W
  let H := open scoped Pointwise in
    ⨅ i, MulAction.stabilizer (V ≃ₗ[K] V) (W i)
  have stable (g : V ≃ₗ[K] V) : g ∈ H ↔ ∀ i, (W i).map g.toLinearMap = W i :=
    Subgroup.mem_iInf

  -- Inclusion is a linear constraint. On invertible maps it implies equality by dimension.
  let S : Submodule K (Module.End K V) :=
    ⨅ i, ⨅ x ∈ W i, (W i).comap (LinearMap.applyₗ x)
  have linear (g : V ≃ₗ[K] V) : g ∈ H ↔ g.toLinearMap ∈ S := by
    rw [stable]
    simp only [S, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.applyₗ_apply_apply]
    constructor
    · exact fun h i x hx => Submodule.map_le_iff_le_comap.mp (h i).le hx
    · exact fun h i => Submodule.eq_of_le_of_finrank_eq
        (Submodule.map_le_iff_le_comap.mpr (fun x hx => h i x hx)) (g.finrank_map_eq (W i))

  -- A finite spanning set of the annihilator cuts out S, even for an infinite family W.
  obtain ⟨E, hE⟩ := S.dualAnnihilator.fg_iff_finiteDimensional.mpr inferInstance
  refine ⟨H, E, stable, ?_, ?_⟩
  · intro g
    rw [linear]
    have eqs := Submodule.coe_dualCoannihilator_span (E : Set (Module.Dual K (Module.End K V)))
    rw [hE, Subspace.dualAnnihilator_dualCoannihilator_eq] at eqs
    exact Set.ext_iff.mp eqs g.toLinearMap

  intro g hg i j U
  have fix := (stable g).mp hg
  constructor
  · -- Tensoring the two inclusions is natural with respect to the ambient action.
    unfold U
    rw [← LinearMap.range_comp, ← TensorProduct.map_comp]
    simp only [TensorProduct.range_map, LinearMap.range_comp, Submodule.range_subtype, fix]
  · intro T
    have mem (k : I) (x : V) : g x ∈ W k ↔ x ∈ W k := by
      simpa only [fix, LinearEquiv.symm_apply_apply] using
        (W k).mem_map_equiv (e := g) (x := g x)
    rw [g.surjective.forall]
    simp only [mem, LinearEquiv.symm_apply_apply]
