import Mathlib

noncomputable section
open Finset MeasureTheory Set Filter Topology
open scoped Classical
namespace SplitLat

theorem tensor {O A R : Type} [CommRing O] [AddCommGroup A] [Module O A]
    [AddCommGroup R] [Module O R] [Module.Flat O R] (W B : Submodule O A) :
    let tens := fun U : Submodule O A =>
      Submodule.span O {y | ∃ a ∈ U, ∃ b : R, y = TensorProduct.tmul O a b}
    tens (W ⊓ B) = tens W ⊓ tens B := by
  intro tens
  have hr (P : Submodule O A) : tens P = (P.subtype.rTensor R).range := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨a,ha,b,rfl⟩
      exact ⟨TensorProduct.tmul O (⟨a,ha⟩ : P) b,rfl⟩
    · rintro _ ⟨z,rfl⟩
      induction z using TensorProduct.inductionOn with
      | tmul a b => exact Submodule.subset_span ⟨a.val,a.property,b,rfl⟩
      | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  have hmono (P Q : Submodule O A) (h : P ≤ Q) : tens P ≤ tens Q := by
    apply Submodule.span_mono
    rintro z ⟨a,ha,t⟩
    exact ⟨a,h ha,t⟩
  refine le_antisymm (le_inf (hmono _ _ inf_le_left) (hmono _ _ inf_le_right)) ?_
  let ι : ↥(W ⊓ B : Submodule O A) →ₗ[O] W := Submodule.inclusion inf_le_left
  have hex : Function.Exact ι (B.mkQ.comp W.subtype) := by
    intro x
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    constructor
    · exact fun h => ⟨⟨x.val,x.property,h⟩,rfl⟩
    · rintro ⟨z,rfl⟩
      exact z.property.2
  rw [hr,hr,hr]
  rintro x ⟨⟨w,rfl⟩,hy⟩
  have hk := (Module.Flat.rTensor_exact R (LinearMap.exact_subtype_mkQ B))
  have hh : (B.mkQ.comp W.subtype).rTensor R w = 0 := by
    rw [LinearMap.rTensor_comp, LinearMap.comp_apply]
    exact (hk _).mpr hy
  obtain ⟨t, rfl⟩ := ((Module.Flat.rTensor_exact R hex) w).mp hh
  refine ⟨t,?_⟩
  have h : W.subtype.comp ι = (W ⊓ B : Submodule O A).subtype := rfl
  rw [← h,LinearMap.rTensor_comp,LinearMap.comp_apply]

end SplitLat
