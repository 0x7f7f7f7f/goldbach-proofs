import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

theorem Conjectures.Liuxiv.BurnsideEndDensity : (∀ (K V : Type) [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] (A : Subalgebra K (Module.End K V)),
  (∀ W : Submodule K V, (∀ f ∈ A, ∀ v ∈ W, f v ∈ W) → W = ⊥ ∨ W = ⊤) →
  A = ⊤) := by
  classical
  intro K V _ _ _ _ _ A h
  cases subsingleton_or_nontrivial V with
  | inl hv =>
    exact top_unique fun f _ => (Subsingleton.elim (0 : Module.End K V) f) ▸ A.zero_mem
  | inr hv =>
    have : IsSimpleModule A V := by
      refine (isSimpleModule_iff A V).mpr ⟨fun W => ?_⟩
      have he := h (W.restrictScalars K) (fun f hf _ hw => W.smul_mem (⟨f,hf⟩ : A) hw)
      simpa only [Submodule.restrictScalars_eq_bot_iff,Submodule.restrictScalars_eq_top_iff] using he
    apply top_unique
    intro f _
    let F : Module.End (Module.End A V) V :=
      { toFun := f
        map_add' := f.map_add
        map_smul' := by
          intro g x
          obtain ⟨a,rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed K).2 g
          exact f.map_smul a x }
    let b := Module.finBasis K V
    obtain ⟨u,hu⟩ := jacobson_density F (Finset.univ.image b)
    have he : f = u.val := b.ext fun i => hu _ (Finset.mem_image_of_mem b (Finset.mem_univ i))
    exact he.symm ▸ u.property
