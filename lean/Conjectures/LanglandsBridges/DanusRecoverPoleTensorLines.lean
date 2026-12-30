import Mathlib

theorem Conjectures.LanglandsBridges.DanusRecoverPoleTensorLines : (by
  classical
  exact
    ∀ (k I U V : Type) [Field k] [Fintype I] [AddCommGroup U] [Module k U]
      [AddCommGroup V] [Module k V] (y : I → U) (h : I → V),
      LinearIndependent k y → (∀ i, h i ≠ 0) →
      (∀ i j, i ≠ j → ∀ c : k, h i ≠ c • h j) →
      let t := fun i => TensorProduct.tmul k (y i) (h i)
      ∀ u v, u ≠ 0 → v ≠ 0 →
        (TensorProduct.tmul k u v ∈ Submodule.span k (Set.range t) ↔
          (∃! i, u ∈ Submodule.span k ({y i} : Set U) ∧
            v ∈ Submodule.span k ({h i} : Set V)))) := by
  classical
  intro k I U V _ _ _ _ _ _ y h hy hh hsep t u v hu hv
  constructor
  · intro ht
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp ht
    obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one k hv
    have hu' : ∑ j, a j • (g (h j) • y j) = u := by
      have e := congrArg (fun z => TensorProduct.rid k U (g.lTensor U z)) ha
      simpa only [t, map_sum, map_smul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
        hg, one_smul] using e
    -- A functional vanishing on all other left factors isolates each active summand.
    have active (i : I) (hi : a i ≠ 0) : ∃ c : k, c • v = h i := by
      obtain ⟨f, hfi, hker⟩ := Submodule.exists_le_ker_of_notMem (hy.notMem_span i)
      have e := congrArg (fun z => TensorProduct.lid k V (f.rTensor V z)) ha
      simp only [t, map_sum, map_smul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul] at e
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at e
      · refine ⟨(a i * f (y i))⁻¹ * f u, ?_⟩
        rw [mul_smul, ← e, ← mul_smul (a i) (f (y i)), inv_smul_smul₀ (mul_ne_zero hi hfi)]
      · intro j _ hji
        have hj : f (y j) = 0 := hker (Submodule.subset_span ⟨j, hji, rfl⟩)
        rw [hj, zero_smul, smul_zero]
    have some_active : ∃ i, a i ≠ 0 := by
      by_contra! hz
      exact hu (by simpa [hz] using hu'.symm)
    obtain ⟨i, hi⟩ := some_active
    obtain ⟨c, hc⟩ := active i hi
    have hc0 : c ≠ 0 := by
      intro hz
      exact hh i (by simpa [hz] using hc.symm)
    have hvi : c⁻¹ • h i = v := by rw [← hc, inv_smul_smul₀ hc0]
    have unique (j : I) (d : k) (hd : d • v = h j) : j = i := by
      by_contra hji
      exact hsep j i hji (d * c⁻¹) (by rw [mul_smul, hvi, hd])
    refine ⟨i, ⟨?_, Submodule.mem_span_singleton.mpr ⟨_, hvi⟩⟩, ?_⟩
    · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at hu'
      · exact Submodule.mem_span_singleton.mpr ⟨a i * g (h i), by rw [mul_smul, hu']⟩
      · intro j _ hji
        have hz : a j = 0 := by
          by_contra hj
          obtain ⟨d, hd⟩ := active j hj
          exact hji (unique j d hd)
        rw [hz, zero_smul]
    · rintro j ⟨_, hj⟩
      obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hj
      have hd0 : d ≠ 0 := by
        intro hz
        exact hv (by simpa [hz] using hd.symm)
      exact unique j d⁻¹ (by rw [← hd, inv_smul_smul₀ hd0])
  · rintro ⟨i, ⟨hyi, hhi⟩, _⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hyi
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hhi
    rw [← hc, ← hd, TensorProduct.smul_tmul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
