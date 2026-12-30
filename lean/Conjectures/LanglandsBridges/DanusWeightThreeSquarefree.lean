import Mathlib

theorem Conjectures.LanglandsBridges.DanusWeightThreeSquarefree : (by
  classical
  exact
    ∀ (k R V I : Type) [Field k] [CommRing R] [Algebra k R] [AddCommGroup V]
      [Module R V] [Module k V] [IsScalarTower k R V] [DecidableEq I] [Fintype I]
      (B : Module.Basis (Finset I) R V) (D L : I → R),
      ((∑ i : I, L i • B {i}) ∈ Submodule.span k (Set.range (fun i => D i • B {i})) ↔
        (∀ i, ∃ c : k, L i = c • D i))) := by
  classical
  intro k R V I _ _ _ _ _ _ _ _ _ B D L
  constructor
  · intro hmem
    have hprop : ∀ v ∈ Submodule.span k (Set.range (fun i => D i • B {i})),
        ∀ i : I, ∃ c : k, B.repr v {i} = c • D i := by
      intro v hv
      refine Submodule.span_induction (p := fun v _ => ∀ i : I, ∃ c : k, B.repr v {i} = c • D i)
        ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨j, rfl⟩ i
        rw [map_smul, Finsupp.smul_apply, B.repr_self, Finsupp.single_apply]
        by_cases hij : ({j} : Finset I) = {i}
        · have hj : j = i := Finset.singleton_injective hij
          subst hj
          exact ⟨1, by simp⟩
        · exact ⟨0, by simp [hij]⟩
      · intro i; exact ⟨0, by simp⟩
      · intro x y _ _ hx hy i
        obtain ⟨cx, hcx⟩ := hx i
        obtain ⟨cy, hcy⟩ := hy i
        refine ⟨cx + cy, ?_⟩
        rw [map_add, Finsupp.add_apply, hcx, hcy, add_smul]
      · intro a x _ hx i
        obtain ⟨cx, hcx⟩ := hx i
        refine ⟨a * cx, ?_⟩
        have hax : a • x = (algebraMap k R a) • x := (algebraMap_smul R a x).symm
        rw [hax, map_smul, Finsupp.smul_apply, hcx, algebraMap_smul, smul_smul]
    intro i
    obtain ⟨c, hc⟩ := hprop _ hmem i
    have hrepr : B.repr (∑ j : I, L j • B {j}) {i} = L i := by
      rw [map_sum, ← Finsupp.applyAddHom_apply, map_sum]; simp only [Finsupp.applyAddHom_apply]; rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        rw [map_smul, Finsupp.smul_apply, B.repr_self, Finsupp.single_apply]
        have hne : ({j} : Finset I) ≠ {i} := fun h => hji (Finset.singleton_injective h)
        simp [hne]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hrepr] at hc
    exact ⟨c, hc⟩
  · intro hL
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨c, hc⟩ := hL i
    rw [hc, smul_assoc]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨i, rfl⟩)
