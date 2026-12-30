import Mathlib

theorem Conjectures.LanglandsBridges.V217Part8RelativeGenerationDescent : (by
  classical
  exact
    ∀ (R A D P M : Type) [CommRing R] [Ring A] [Ring D] [Algebra R A]
      [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M] [Module A M]
      [IsScalarTower R A M] [Module D (TensorProduct R P M)]
      (l : P →ₗ[R] R) (p : P), l p = 1 →
      (∀ N : Submodule A M, ∀ d : D, ∀ a : P, ∀ m ∈ N,
        d • TensorProduct.tmul R a m ∈
          Submodule.span R {z : TensorProduct R P M |
            ∃ b : P, ∃ x ∈ N, z = TensorProduct.tmul R b x}) →
      (∀ d : D, ∀ r : R, ∀ x : TensorProduct R P M, d • (r • x) = r • (d • x)) →
      Module.Finite D (TensorProduct R P M) → Module.Finite A M) := by
  classical
  intro R A D P M _ _ _ _ _ _ _ _ _ _ _ l p hp hs hc hfin
  let N := fun s : Finset M => Submodule.span A (s : Set M)
  let U := fun s : Finset M => Submodule.span R {z : TensorProduct R P M |
    ∃ b : P, ∃ x ∈ N s, z = TensorProduct.tmul R b x}
  have hmono {s t : Finset M} (h : s ⊆ t) : U s ≤ U t := by
    apply Submodule.span_mono
    rintro _ ⟨b,x,hx,rfl⟩
    exact ⟨b,x,Submodule.span_mono (Finset.coe_subset.mpr h) hx,rfl⟩
  have hex (z : TensorProduct R P M) : ∃ s, z ∈ U s := by
    refine TensorProduct.inductionOn z ?_ ?_
    · intro b x
      exact ⟨{x},Submodule.subset_span ⟨b,x,Submodule.subset_span (by simp),rfl⟩⟩
    · rintro z y ⟨s,hs⟩ ⟨t,ht⟩
      exact ⟨s ∪ t,(U _).add_mem (hmono Finset.subset_union_left hs)
        (hmono Finset.subset_union_right ht)⟩
  choose S hS using hex
  obtain ⟨T,hT⟩ := hfin.fg_top
  let s := T.biUnion S
  have hd (d : D) (z : TensorProduct R P M) (hz : z ∈ U s) : d • z ∈ U s := by
    refine Submodule.span_induction (p := fun z _ => d • z ∈ U s) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨b,x,hx,rfl⟩
      exact hs (N s) d b x hx
    · rw [smul_zero]; exact (U s).zero_mem
    · intro x y _ _ h1 h2
      rw [smul_add]
      exact (U s).add_mem h1 h2
    · intro r z _ h
      rw [hc]
      exact (U s).smul_mem r h
  have hall (z : TensorProduct R P M) : z ∈ U s := by
    have hz : z ∈ Submodule.span D (T : Set (TensorProduct R P M)) := by rw [hT]; simp
    refine Submodule.span_induction (p := fun z _ => z ∈ U s) ?_ (U s).zero_mem
      (fun _ _ _ _ => (U s).add_mem) (fun d z _ => hd d z) hz
    intro x hx
    exact hmono (show S x ⊆ s from fun y hy => Finset.mem_biUnion.mpr ⟨x,hx,hy⟩) (hS x)
  let F := (TensorProduct.lid R M).toLinearMap.comp (TensorProduct.map l (LinearMap.id : M →ₗ[R] M))
  have ht (b : P) (x : M) : F (TensorProduct.tmul R b x) = l b • x := by
    simp [F]
  have hmap (z : TensorProduct R P M) : F z ∈ N s := by
    refine Submodule.span_induction (p := fun z _ => F z ∈ N s) ?_ ?_ ?_ ?_ (hall z)
    · rintro _ ⟨b,x,hx,rfl⟩
      rw [ht]
      exact (N s).smul_of_tower_mem _ hx
    · rw [map_zero]; exact (N s).zero_mem
    · intro x y _ _ h1 h2
      rw [map_add]
      exact (N s).add_mem h1 h2
    · intro r z _ h
      rw [map_smul]
      exact (N s).smul_of_tower_mem _ h
  refine ⟨s,top_unique fun x _ => ?_⟩
  simpa only [ht,hp,one_smul] using hmap (TensorProduct.tmul R p x)
