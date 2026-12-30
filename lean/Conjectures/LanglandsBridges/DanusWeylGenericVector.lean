import Mathlib

theorem Conjectures.LanglandsBridges.DanusWeylGenericVector : (by
  classical
  exact
    ∀ (W V I R : Type) [Group W] [Finite W] [Finite R]
      [AddCommGroup V] [Module ℝ V] (ρ : Representation ℝ W V)
      (β : R → Module.Dual ℝ V) (v : I → V),
      ∃ x ∈ Submodule.span ℝ (Set.range v),
        (∀ w, (ρ w x = x ↔ (∀ i, ρ w (v i) = v i))) ∧
        ∀ r, (β r x = 0 ↔ (∀ i, β r (v i) = 0))) := by
  classical
  intro W V I R _ _ _ _ _ ρ β v
  let S := Submodule.span ℝ (Set.range v)
  let K : W ⊕ R → Submodule ℝ V :=
    Sum.elim (fun w => LinearMap.ker (ρ w - LinearMap.id)) (fun r => LinearMap.ker (β r))
  let P (j : {j : W ⊕ R // ¬ S ≤ K j}) := (K j.val).comap S.subtype
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top P
    (fun j h => j.property (Submodule.comap_subtype_eq_top.mp h))
  have hK (j : W ⊕ R) : (x : V) ∈ K j ↔ ∀ i, v i ∈ K j := by
    constructor
    · intro h
      have hle : S ≤ K j := by
        by_contra hn
        exact hx ⟨j, hn⟩ h
      exact fun i => hle (Submodule.subset_span (Set.mem_range_self i))
    · intro h
      have hle : S ≤ K j := Submodule.span_le.mpr (Set.range_subset_iff.mpr h)
      exact hle x.property
  refine ⟨x, x.property, ?_, ?_⟩
  · intro w
    simpa only [K, Sum.elim_inl, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.id_apply, sub_eq_zero] using hK (.inl w)
  · intro r
    exact hK (.inr r)
