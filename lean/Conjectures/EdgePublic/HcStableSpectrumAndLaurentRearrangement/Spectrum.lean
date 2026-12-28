import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Stable

theorem spectrum (V I:Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      [Fintype I] (B:Module.End ℂ V) (R:Submodule ℂ V) (N:ℕ)
      (a:Fin (N+1) → ℂ) (u:I → V) (e:I → Fin (N+1))
      (he:∀ i, B (u i) = a (e i) • u i) (hr:R=Submodule.span ℂ (Set.range u)) :
    (∃ s:Finset I, LinearIndependent ℂ (fun i:s => u i.val) ∧
        Submodule.span ℂ (u '' (s:Set I))=R) ∧
    ∀ z:ℂ, ∀ v∈R, v≠0 → B v=z • v → ∃ i, z=a i := by
  constructor
  · have h0 : LinearIndepOn ℂ u ∅ := by
      exact linearIndepOn_empty ℂ u
    obtain ⟨s, -, -, hs, hi⟩ :=
      exists_linearIndepOn_extension h0 (Set.empty_subset (Set.univ : Set I))
    refine ⟨s.toFinset, ?_, ?_⟩
    · change LinearIndepOn ℂ u (s.toFinset : Set I)
      simpa only [Set.coe_toFinset] using hi
    · rw [Set.coe_toFinset, hr]
      rw [Set.image_univ] at hs
      exact le_antisymm (Submodule.span_mono (Set.image_subset_range _ _))
        (Submodule.span_le.mpr hs)
  · intro z v hv hn hz
    by_contra h
    have hout : z ∉ Set.range a := fun ⟨i, hi⟩ => h ⟨i, hi.symm⟩
    have hle : R ≤ ⨆ w ∈ Set.range a, B.eigenspace w := by
      rw [hr, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      apply Submodule.mem_iSup_of_mem (a (e i))
      apply Submodule.mem_iSup_of_mem (Set.mem_range_self (e i))
      exact Module.End.mem_eigenspace_iff.mpr (he i)
    exact hn (Submodule.disjoint_def.mp (B.eigenspaces_iSupIndep.disjoint_biSup hout)
      v (Module.End.mem_eigenspace_iff.mpr hz) (hle hv))

end Stable
end
