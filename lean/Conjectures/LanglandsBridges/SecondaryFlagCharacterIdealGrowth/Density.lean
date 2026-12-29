import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.LinearAlgebra.StdBasis

namespace FlagGrowth

open Module Submodule

variable {k V Γ : Type} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [Group Γ]

-- 在简单模上，交换子全是标量，故任意线性映射都满足稠密定理的前提。
theorem fullAction (A : Subalgebra k (End k V)) [IsSimpleModule A V] (T : End k V) :
    T ∈ A := by
  classical
  let F : End (End A V) V :=
    { toFun := T
      map_add' := T.map_add
      map_smul' := by
        intro a v
        obtain ⟨c, rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed
          (A := A) (V := V) k).surjective a
        change T (c • v) = c • T v
        exact T.map_smul c v }
  let e := Module.finBasis k V
  obtain ⟨a, ha⟩ := jacobson_density F (Finset.univ.image e)
  have eq : T = a.val := by
    apply e.ext
    intro i
    exact ha (e i) (Finset.mem_image_of_mem e (Finset.mem_univ i))
  exact eq.symm ▸ a.property

-- 群像已对乘法封闭，所以生成代数就是其线性张成。
theorem spanAction [Nontrivial V] (ρ : Γ →* End k V)
    (irr : ∀ W : Submodule k V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤)
    (T : End k V) : T ∈ span k (Set.range ρ) := by
  let A := Algebra.adjoin k (Set.range ρ)
  have : IsSimpleModule A V := by
    apply (isSimpleModule_iff A V).mpr
    refine ⟨fun W => ?_⟩
    have h := irr (W.restrictScalars k) (fun g x hx =>
      W.smul_mem (⟨ρ g, Algebra.subset_adjoin (Set.mem_range_self g)⟩ : A) hx)
    rcases h with h | h
    · left
      exact bot_unique fun x hx => h.le hx
    · right
      exact top_unique fun x hx => h.ge hx
  have ht : T ∈ A.toSubmodule := fullAction A T
  change T ∈ (Algebra.adjoin k (Set.range ρ)).toSubmodule at ht
  rw [Algebra.adjoin_eq_span] at ht
  exact span_mono (show (↑(Submonoid.closure (Set.range ρ)) : Set (End k V)) ⊆ Set.range ρ from
    show Submonoid.closure (Set.range ρ) ≤ MonoidHom.mrange ρ from
      Submonoid.closure_le.mpr (fun _ h => h)) ht

end FlagGrowth
