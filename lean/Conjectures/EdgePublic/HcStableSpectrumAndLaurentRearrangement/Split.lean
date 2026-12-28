import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Stable

theorem splitR (V I:Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      [Fintype I] (B:Module.End ℂ V) (R:Submodule ℂ V) (N:ℕ)
      (a:Fin (N+1) → ℂ) (u:I → V) (e:I → Fin (N+1))
      (he:∀ i, B (u i) = a (e i) • u i) (hr:R=Submodule.span ℂ (Set.range u)) :
    ∃ Q:Fin (N+1) → (R →ₗ[ℂ] V), (∀ i x, Q i x ∈ R ∧ B (Q i x) = a i • Q i x) ∧
      ∀ x : R, ∑ i, Q i x = (x:V) := by
  let f := Fintype.linearCombination ℂ u
  have hf : R = LinearMap.range f := hr.trans (Fintype.range_linearCombination ℂ u).symm
  rw [hf]
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let p (j : I) : LinearMap.range f →ₗ[ℂ] V :=
    ((LinearMap.proj j).comp g).smulRight (u j)
  have hp (j : I) (x : LinearMap.range f) : p j x = g x j • u j := rfl
  refine ⟨fun i => ∑ j ∈ univ.filter (fun j => e j = i), p j, ?_, ?_⟩
  · intro i x
    simp only [LinearMap.sum_apply, hp]
    constructor
    · apply Submodule.sum_mem
      intro j _
      apply Submodule.smul_mem
      rw [← hf, hr]
      exact Submodule.subset_span (Set.mem_range_self j)
    · rw [map_sum, Finset.smul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [map_smul, he, (mem_filter.mp hj).2, smul_comm]
  · intro x
    simp only [LinearMap.sum_apply, hp]
    simp only [Finset.sum_filter]
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, ite_true]
    exact congrArg Subtype.val (LinearMap.congr_fun hg x)

end Stable
