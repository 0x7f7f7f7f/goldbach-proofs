import Mathlib

namespace SliceHull

open TensorProduct

variable {K A B C : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup C] [Module K C]

variable (A) in
/-- Evaluate the second factor of a tensor against a linear functional. -/
noncomputable def slice (f : B →ₗ[K] K) : A ⊗[K] B →ₗ[K] A :=
  (TensorProduct.rid K A).toLinearMap.comp (f.lTensor A)

theorem slice_tmul (f : B →ₗ[K] K) (x : A) (y : B) :
    slice A f (x ⊗ₜ[K] y) = f y • x := by
  simp [slice]

theorem slice_natural (u : A →ₗ[K] C) (f : B →ₗ[K] K) (z : A ⊗[K] B) :
    slice C f (u.rTensor B z) = u (slice A f z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [slice_tmul]
  | add x y hx hy => simp [hx, hy]

/-- The space of left coefficients of a tensor. -/
noncomputable def hull (z : A ⊗[K] B) : Submodule K A :=
  Submodule.span K (Set.range fun f : B →ₗ[K] K => slice A f z)

/-- Basis coordinates recover all the left coefficients needed to reconstruct z. -/
theorem hull_le_iff (z : A ⊗[K] B) (V : Submodule K A) :
    hull z ≤ V ↔ z ∈ LinearMap.range (V.subtype.rTensor B) := by
  constructor
  · intro h
    let b := Module.Free.chooseBasis K B
    let e : A ⊗[K] B ≃ₗ[K] _ := TensorProduct.equivFinsuppOfBasisRight b
    rw [← e.symm_apply_apply z, TensorProduct.equivFinsuppOfBasisRight_symm_apply,
      Finsupp.sum]
    apply Submodule.sum_mem
    intro i _
    have hi : e z i ∈ V := by
      rw [TensorProduct.equivFinsuppOfBasisRight_apply]
      exact h (Submodule.subset_span ⟨b.coord i, rfl⟩)
    exact ⟨(⟨e z i, hi⟩ : V) ⊗ₜ[K] b i, rfl⟩
  · rintro ⟨w, rfl⟩
    apply Submodule.span_le.mpr
    rintro _ ⟨f, rfl⟩
    change slice A f (V.subtype.rTensor B w) ∈ V
    rw [slice_natural]
    exact (slice V f w).property

theorem hull_finite (z : A ⊗[K] B) : FiniteDimensional K (hull z) := by
  obtain ⟨V, hV, hs⟩ := TensorProduct.exists_finite_submodule_left_of_setFinite
    {z} (Set.finite_singleton z)
  have h := (hull_le_iff z V).mpr (hs (Set.mem_singleton z))
  exact FiniteDimensional.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

/-- Contracting the last tensor factor is independent of the parenthesization. -/
theorem slice_assoc (f : C →ₗ[K] K) (z : A ⊗[K] (B ⊗[K] C)) :
    slice (A ⊗[K] B) f ((TensorProduct.assoc K A B C).symm z) =
      (slice B f).lTensor A z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx, hy]
  | tmul a t =>
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp [tmul_add, hx, hy]
    | tmul b c => simp [slice_tmul, tmul_smul]

variable [Coalgebra K A]

open Coalgebra (comul)

/-- Coassociativity moves an evaluation on the right through the coproduct. -/
theorem comul_slice (a : A) (f : A →ₗ[K] K) :
    comul (R := K) (slice A f (comul a)) = ((slice A f).comp comul).lTensor A (comul a) := by
  rw [← slice_natural, ← Coalgebra.coassoc_symm_apply, slice_assoc,
    LinearMap.lTensor_comp_apply]

theorem mem_hull (a : A) : a ∈ hull (comul (R := K) a) := by
  refine Submodule.subset_span ⟨Coalgebra.counit, ?_⟩
  simp [slice]

theorem hull_stable (a : A) :
    let Δ : A →ₗ[K] A ⊗[K] A := comul
    hull (Δ a) ≤ (LinearMap.range ((hull (Δ a)).subtype.rTensor A)).comap Δ := by
  intro Δ
  let U := hull (Δ a)
  obtain ⟨t, ht⟩ := (hull_le_iff (Δ a) U).mp le_rfl
  apply Submodule.span_le.mpr
  rintro _ ⟨f, rfl⟩
  change Δ (slice A f (Δ a)) ∈ LinearMap.range (U.subtype.rTensor A)
  rw [comul_slice, ← ht]
  let g := (slice A f).comp Δ
  refine ⟨g.lTensor U t, ?_⟩
  change ((U.subtype.rTensor A).comp (g.lTensor U)) t = ((g.lTensor A).comp (U.subtype.rTensor A)) t
  rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]

end SliceHull

theorem Conjectures.Liuxiv.CoalgebraSliceHull : (∀ (K A : Type) [Field K] [AddCommGroup A] [Module K A] [Coalgebra K A] (a : A),
  let Δ : A →ₗ[K] TensorProduct K A A := Coalgebra.comul
  let stable := fun V : Submodule K A =>
    ∀ x ∈ V, Δ x ∈ LinearMap.range (TensorProduct.map V.subtype (LinearMap.id (R := K) (M := A)))
  let U := Submodule.span K (Set.range (fun f : A →ₗ[K] K =>
    TensorProduct.rid K A (TensorProduct.map LinearMap.id f (Δ a))))
  FiniteDimensional K U ∧ a ∈ U ∧ stable U ∧
    ∀ V : Submodule K A, a ∈ V → stable V → U ≤ V) := by
  intro K A _ _ _ _ a
  let d : A →ₗ[K] TensorProduct K A A := Coalgebra.comul
  refine ⟨SliceHull.hull_finite (d a), SliceHull.mem_hull (K := K) a,
    fun _ hx => SliceHull.hull_stable (K := K) a hx, ?_⟩
  intro V ha hs
  exact (SliceHull.hull_le_iff (d a) V).mpr (hs a ha)
