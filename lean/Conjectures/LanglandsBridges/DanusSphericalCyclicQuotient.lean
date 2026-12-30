import Mathlib

theorem Conjectures.LanglandsBridges.DanusSphericalCyclicQuotient : (by
  classical
  exact
    ∀ (A V I : Type) [Ring A] [Algebra ℂ A] [AddCommGroup V]
      [Module A V] [Module ℂ V] [IsScalarTower ℂ A V]
      (s : V) (J : Set A) (T : I → A) (c : I → ℂ),
      s ≠ 0 → Submodule.span A {s} = ⊤ →
      (∀ j ∈ J, j • s = s) → (∀ i, T i • s = c i • s) →
      ∃ N : Submodule A V, IsCoatom N ∧
        IsSimpleModule A (V ⧸ N) ∧
        let v := N.mkQ s
        v ≠ 0 ∧ Submodule.span A {v} = ⊤ ∧
          (∀ j ∈ J, j • v = v) ∧ (∀ i, T i • v = c i • v)) := by
  intro A V I _ _ _ _ _ _ s J T c hs hg hj ht
  have : Nontrivial V := ⟨s,0,hs⟩
  have : Module.Finite A V := ⟨⟨{s},by simpa using hg⟩⟩
  obtain ⟨N,hN,_⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule A V)).resolve_left bot_ne_top
  refine ⟨N,hN,isSimpleModule_iff_isCoatom.mpr hN,?_⟩
  intro v
  have hv : v ≠ 0 := by
    intro e
    have h : s ∈ N := (Submodule.Quotient.mk_eq_zero N).mp e
    apply hN.1
    apply top_unique
    rw [← hg]
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h)
  refine ⟨hv,?_,?_,?_⟩
  · rw [show Submodule.span A {v} = Submodule.map N.mkQ (Submodule.span A {s}) by rw [Submodule.map_span,Set.image_singleton],hg,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr N.mkQ_surjective
  · intro j hj'
    exact (map_smul N.mkQ j s).symm.trans (congrArg N.mkQ (hj j hj'))
  · intro i
    change T i • (N.mkQ s) = c i • N.mkQ s
    rw [← map_smul,ht]
    exact (N.mkQ.restrictScalars ℂ).map_smul _ _
