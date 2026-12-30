import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

open scoped IntermediateField.algebraAdjoinAdjoin

private lemma dm_algebraic {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : Set L) (u : L) (h : IsIntegral (IntermediateField.adjoin k P) u) :
    IsAlgebraic (Algebra.adjoin k P) u :=
  h.isAlgebraic.restrictScalars (Algebra.adjoin k P)

set_option maxHeartbeats 1400000 in

theorem Conjectures.LanglandsBridges.DanusEightIndependentMoments : (by
  classical
  exact
    ∀ (k L : Type) [Field k] [Field L] [Algebra k L]
      (x : Fin 248 → L) (a : Fin 8 → L),
      let p := fun r : Fin 248 => ∑ i : Fin 248, x i ^ (r.val + 1)
      let K := IntermediateField.adjoin k (Set.range p)
      AlgebraicIndependent k a →
      (∀ j, a j ∈ Submodule.span k (Set.range x)) →
      (∀ i, IsIntegral K (x i)) →
      ∃ e : Fin 8 ↪ Fin 248, AlgebraicIndependent k (p ∘ e)) := by
  classical
  intro k L _ _ _ x a p K ha hspan hint
  let M := AlgebraicIndependent.matroid k L
  have hai : M.Indep (Set.range a) :=
    AlgebraicIndependent.matroid_indep_iff.mpr ha.coe_range
  have hsub : Set.range a ⊆ M.closure (Set.range p) := by
    unfold M
    rw [AlgebraicIndependent.matroid_closure_eq]
    let A := Algebra.adjoin k (Set.range p)
    let S := (Subalgebra.algebraicClosure A L).restrictScalars k
    have hle : Submodule.span k (Set.range x) ≤ S.toSubmodule := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change IsAlgebraic (Algebra.adjoin k (Set.range p)) (x i)
      exact dm_algebraic (k := k) (Set.range p) (x i) (hint i)
    rintro _ ⟨i, rfl⟩
    exact hle (hspan i)
  obtain ⟨T, hT⟩ := M.exists_isBasis (Set.range p) (Set.subset_univ _)
  have hcard := hai.cardinalMk_le_isBasis hT.isBasis_closure_right hsub
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp hcard
  let b : Fin 8 → ↥T := fun i => f ⟨a i, Set.mem_range_self i⟩
  have hb : Function.Injective b := by
    intro i j h
    have he : (⟨a i, Set.mem_range_self i⟩ : ↥(Set.range a)) =
        ⟨a j, Set.mem_range_self j⟩ := f.injective h
    exact ha.injective (congrArg Subtype.val he)
  have ht : AlgebraicIndependent k (fun z : ↥T => z.val) :=
    AlgebraicIndependent.matroid_indep_iff.mp hT.indep
  have hr (i : Fin 8) : ∃ j : Fin 248, p j = (b i).val := hT.subset (b i).property
  let r (i : Fin 8) := (hr i).choose
  have he (i : Fin 8) : p (r i) = (b i).val := (hr i).choose_spec
  have hinj : Function.Injective r := by
    intro i j hij
    exact hb (Subtype.ext ((he i).symm.trans ((congrArg p hij).trans (he j))))
  refine ⟨⟨r, hinj⟩, ?_⟩
  change AlgebraicIndependent k (fun i => p (r i))
  rw [funext he]
  exact ht.comp b hb
