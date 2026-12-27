import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.Integral

-- SPDX-License-Identifier: Apache-2.0
-- Adapted for the pure quartic field of radicand seven from the Goldbach mini-fleet
-- AntoQuarticPureThreeAllspaceEvenSumConjecture development.
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Some basis and norm arguments adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture.FieldSupply.

/-!
# Norm in the integral power basis
-/

open Polynomial NumberField Module
open scoped Classical nonZeroDivisors

noncomputable section

namespace Quartic7.Field

def ofQuad : Quad →+ O where
  toFun v := v.1 + v.2.1 * root + v.2.2.1 * root^2 + v.2.2.2 * root^3
  map_zero' := by simp
  map_add' := by
    intro x y
    simp only [Prod.fst_add,Prod.snd_add,Int.cast_add]
    ring

lemma ofQuad_def (a b c d : ℤ) :
    ofQuad (a,b,c,d) = (a:O) + b * root + c * root^2 + d * root^3 := rfl

set_option maxHeartbeats 800000 in
lemma ofQuad_mul (x y : Quad) : ofQuad (prod x y) = ofQuad x * ofQuad y := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨e,f,g,h⟩
  simp only [prod,ofQuad_def]
  push_cast
  linear_combination -((b:O)*h + c*g + d*f + (c*h+d*g)*root + d*h*root^2)*root_quart

lemma ofQuad_one : ofQuad one = 1 := by simp [one,ofQuad_def]

lemma repr_ofQuad (a b c d : ℤ) (i : Fin 4) :
    integral.repr (ofQuad (a,b,c,d)) i = ![a,b,c,d] i := by
  have h : ofQuad (a,b,c,d) =
      a • integral 0 + b • integral 1 + c • integral 2 + d • integral 3 := by
    simp [ofQuad_def,integral_apply,zsmul_eq_mul]
  simp only [h,map_add,map_zsmul,Basis.repr_self]
  fin_cases i <;> simp

lemma ofQuad_inj : Function.Injective ofQuad := by
  rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ he
  have H (i : Fin 4) := congrArg (fun u ↦ integral.repr u i) he
  exact Prod.ext ((repr_ofQuad _ _ _ _ 0).symm.trans ((H 0).trans (repr_ofQuad _ _ _ _ 0)))
    (Prod.ext ((repr_ofQuad _ _ _ _ 1).symm.trans ((H 1).trans (repr_ofQuad _ _ _ _ 1)))
      (Prod.ext ((repr_ofQuad _ _ _ _ 2).symm.trans ((H 2).trans (repr_ofQuad _ _ _ _ 2)))
        ((repr_ofQuad _ _ _ _ 3).symm.trans ((H 3).trans (repr_ofQuad _ _ _ _ 3)))))

lemma ofQuad_onto : Function.Surjective ofQuad := by
  intro x
  let c := integral.repr x
  refine ⟨(c 0,c 1,c 2,c 3),?_⟩
  have hx := integral.sum_repr x
  rw [Fin.sum_univ_four] at hx
  simpa [c,ofQuad_def,integral_apply,zsmul_eq_mul] using hx

def coords : Quad ≃+ O :=
  AddEquiv.ofBijective ofQuad ⟨ofQuad_inj, ofQuad_onto⟩

def std (j : Fin 4) : Quad := ![(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)] j

lemma std_eq (j : Fin 4) : integral j = ofQuad (std j) := by
  fin_cases j <;> simp [std, integral_apply, ofQuad_def]

def mat (a b c d : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![a, 7*d, 7*c, 7*b; b, a, 7*d, 7*c; c, b, a, 7*d; d, c, b, a]

set_option maxHeartbeats 600000 in
lemma mul_matrix (a b c d : ℤ) :
    Algebra.leftMulMatrix integral (ofQuad (a,b,c,d)) = mat a b c d := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, std_eq, ← ofQuad_mul]
  fin_cases j <;> fin_cases i <;> simp [std,prod,repr_ofQuad,mat]

set_option maxHeartbeats 1200000 in
lemma det_matrix (a b c d : ℤ) : (mat a b c d).det = normForm (a,b,c,d) := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply,normForm]
  norm_num [mat, Fin.succAbove, Fin.succ, Fin.castSucc]
  ring

lemma norm_eq (v : Quad) : Algebra.norm ℤ (ofQuad v) = normForm v := by
  rcases v with ⟨a,b,c,d⟩
  rw [Algebra.norm_eq_matrix_det integral,mul_matrix,det_matrix]

theorem prime_of_good {v : Quad} (hv : good v) : Prime (ofQuad v) := by
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [Ideal.absNorm_span_singleton,norm_eq]
  exact (Nat.prime_iff.mp hv).irreducible

end Quartic7.Field

namespace Quartic7
open Quartic7.Field

theorem norm_ne {x : Quad} (hx : x ≠ 0) : normForm x ≠ 0 := by
  rw [← norm_eq,Algebra.norm_ne_zero_iff]
  exact fun h ↦ hx (ofQuad_inj (h.trans (map_zero _).symm))

end Quartic7

end
