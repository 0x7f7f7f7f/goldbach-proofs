import Mathlib

theorem Conjectures.LanglandsBridges.V222Part3ExteriorReturnMinors : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V]
      (n : ℕ) (b : Module.Basis (Fin n) k V) (A : V ≃ₗ[k] V)
      (F : ExteriorAlgebra k V ≃ₐ[k] ExteriorAlgebra k V),
      (∀ x, F (ExteriorAlgebra.ι k x) = ExteriorAlgebra.ι k (A x)) →
      let M := LinearMap.toMatrix b b A.toLinearMap
      ∀ d : ℕ, ∀ j : Fin d ↪o Fin n,
        F (ExteriorAlgebra.ιMulti k d (b ∘ j)) =
          ∑ i : Fin d ↪o Fin n, (M.submatrix i j).det •
            ExteriorAlgebra.ιMulti k d (b ∘ i)) := by
  classical
  intro k V _ _ _ n b A F hF M d j
  let x := exteriorPower.ιMulti k d (fun c => A (b (j c)))
  have h1 : F (ExteriorAlgebra.ιMulti k d (b ∘ j)) = ExteriorAlgebra.ιMulti k d (fun c => A (b (j c))) := by
    rw [ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
    congr 2
    funext c
    exact hF _
  have h2 := (b.exteriorPower d).sum_repr x
  have h3 := congrArg Subtype.val h2
  rw [h1]
  refine h3.symm.trans ?_
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Fintype.sum_equiv Set.powersetCard.ofFinEmbEquiv.symm _ _ fun s => ?_
  rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti, exteriorPower.basis_apply]
  have h4 : (Matrix.of fun i c => b.coord (Set.powersetCard.ofFinEmbEquiv.symm s c) (A (b (j i)))).det
      = (M.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) j).det := by
    rw [← Matrix.det_transpose]
    congr 1
    ext i c
    simp only [M, Matrix.transpose_apply, Matrix.of_apply, Matrix.submatrix_apply, LinearMap.toMatrix_apply, Module.Basis.coord_apply]
    rfl
  rw [h4]
  rfl
