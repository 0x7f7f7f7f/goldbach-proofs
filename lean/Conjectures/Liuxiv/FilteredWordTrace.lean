import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Trace

open Matrix

theorem Conjectures.Liuxiv.FilteredWordTrace : (∀ (R I S : Type) [CommRing R] [Fintype I] [DecidableEq I]
  (n : ℕ) (b : I → Fin n) (M : S → Matrix I I R),
  (∀ s, (M s).BlockTriangular b) →
  ∀ w : List S, Matrix.trace (w.map M).prod =
    ∑ j : Fin n, Matrix.trace
      (w.map fun s => (M s).submatrix
        (fun i : {i // b i = j} => i.val) (fun i : {i // b i = j} => i.val)).prod) := by
  classical
  intro R I S _ _ _ n b M hM w
  let block := fun (j : Fin n) (A : Matrix I I R) =>
    A.submatrix (fun i : {i // b i = j} => i.val) (fun i : {i // b i = j} => i.val)
  have product : ∀ l : List S, (l.map M).prod.BlockTriangular b ∧
      ∀ j, block j (l.map M).prod = (l.map fun s => block j (M s)).prod := by
    intro l
    induction l with
    | nil =>
      refine ⟨Matrix.blockTriangular_one, ?_⟩
      intro j
      simp only [List.map_nil,List.prod_nil]
      exact Matrix.submatrix_one _ Subtype.val_injective
    | cons s l ih =>
      simp only [List.map_cons,List.prod_cons]
      refine ⟨(hM s).mul ih.1, ?_⟩
      intro j
      rw [← ih.2 j]
      ext x y
      simp only [block, Matrix.submatrix_apply, Matrix.mul_apply]
      let f := fun z : I => M s x.val z * (l.map M).prod z y.val
      change (∑ z : I, f z) = ∑ z : {i // b i = j}, f z
      rw [← Fintype.sum_subtype_add_sum_subtype (fun z => b z = j) f]
      refine add_eq_left.mpr (Finset.sum_eq_zero ?_)
      intro z _
      rcases lt_or_gt_of_ne z.property with h | h
      · exact mul_eq_zero_of_left (hM s (h.trans_eq x.property.symm)) _
      · exact mul_eq_zero_of_right _ (ih.1 (y.property.trans_lt h))
  change Matrix.trace (w.map M).prod = ∑ j, Matrix.trace (w.map fun s => block j (M s)).prod
  simp_rw [← (product w).2]
  exact (Fintype.sum_fiberwise b (fun i => (w.map M).prod i i)).symm
