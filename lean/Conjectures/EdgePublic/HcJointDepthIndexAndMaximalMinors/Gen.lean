import Conjectures.EdgePublic.HcJointDepthIndexAndMaximalMinors.Quotient

noncomputable section
open Finset Matrix
open scoped Classical
namespace JumpMax

theorem genBasis (p h r : ℕ) [Fact p.Prime] (B : Fin h → Fin r → ℚ_[p])
    (f : Fin r → Fin h ⊕ Fin r) :
    let w : Fin h ⊕ Fin r → Fin r → ℚ_[p] := Sum.elim B (fun i => Pi.single i 1)
    let Y := Matrix.of (w ∘ f)
    let E := Fin r → ℚ_[p]
    let Z : Submodule ℤ_[p] E := Submodule.span ℤ_[p]
      (Set.range fun i : Fin r => (Pi.single i (1 : ℚ_[p]) : E))
    let L := Z ⊔ Submodule.span ℤ_[p] (Set.range B)
    Y.det ≠ 0 → (∀ i j, ‖((w i) ᵥ* Y⁻¹) j‖ ≤ 1) →
    (∀ x : Fin r → ℤ_[p], (incl p r x) ᵥ* Y ∈ L) ∧
    (∀ z ∈ L, ∃ x : Fin r → ℤ_[p], (incl p r x) ᵥ* Y = z) := by
  intro w Y E Z L hd hb
  let S := Submodule.span ℤ_[p] (Set.range fun j => Y j)
  have repr (z : E) : z ∈ S ↔ ∃ x : Fin r → ℤ_[p], incl p r x ᵥ* Y = z := by
    unfold S
    rw [Submodule.mem_span_range_iff_exists_fun]
    simp_rw [vecMul_eq_sum]
    rfl
  have hw (i : Fin h ⊕ Fin r) : w i ∈ L := by
    cases i with
    | inl i =>
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self i))
    | inr i =>
      exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self i))
  have hs : S ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact hw (f j)
  have hrep (i : Fin h ⊕ Fin r) : w i ∈ S := by
    apply (repr _).mpr
    refine ⟨fun j => ⟨(w i ᵥ* Y⁻¹) j, hb i j⟩, ?_⟩
    change w i ᵥ* Y⁻¹ ᵥ* Y = w i
    rw [vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), vecMul_one]
  have hl : L ≤ S := by
    refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨j, rfl⟩
      exact hrep (Sum.inr j)
    · rintro _ ⟨j, rfl⟩
      exact hrep (Sum.inl j)
  exact ⟨fun x => hs ((repr _).mpr ⟨x, rfl⟩), fun z hz => (repr z).mp (hl hz)⟩

end JumpMax
