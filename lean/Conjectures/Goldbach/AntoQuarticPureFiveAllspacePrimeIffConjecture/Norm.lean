import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.Integral
-- SPDX-License-Identifier: Apache-2.0
-- The power-basis computation is adapted from dhw1225's cubic-81 FieldSupply
-- and the Goldbach mini-fleet mixed quartic ports for radicands 2 and 3.

/-!
# Norm of an element in the enlarged lattice

Doubling maps the lattice into the rational power basis. This permits
computing the norm without assuming the lattice is already saturated.
-/

open Polynomial NumberField Module
open scoped Classical nonZeroDivisors

noncomputable section
namespace Quartic5.Field

def ofQuad : Quad →+ O where
  toFun v := v.1 + v.2.1 * root + v.2.2.1 * golden + v.2.2.2 * root * golden
  map_zero' := by simp
  map_add' := by
    intro x y
    simp only [Prod.fst_add,Prod.snd_add,Int.cast_add]
    ring

lemma ofQuad_def (a b c d : ℤ) :
    ofQuad (a,b,c,d) = (a:O) + b * root + c * golden + d * root * golden := rfl

lemma ofQuad_val (a b c d : ℤ) :
    algebraMap O K (ofQuad (a,b,c,d)) = (a:K) + b*t + c*phi + d*t*phi := by
  simp only [ofQuad_def,map_add,map_mul,map_intCast]
  rfl

set_option maxHeartbeats 1000000 in
lemma ofQuad_mul (x y : Quad) : ofQuad (prod x y) = ofQuad x * ofQuad y := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨e,f,g,h⟩
  apply FaithfulSMul.algebraMap_injective O K
  simp only [prod,map_mul,ofQuad_val,phi]
  push_cast
  linear_combination -(((2*(b:K)+d)*h+c*g+d*(2*f+h)+(c*h+d*g)*t+d*h*t^2)/4)*quart

lemma ofQuad_one : ofQuad one = 1 := by simp [one,ofQuad_def]

def qp (a b c d : ℚ) : K := a + b * t + c * t^2 + d * t^3

lemma qp_repr (a b c d : ℚ) (i : Fin 4) :
    basisQ.repr (qp a b c d) i = ![a,b,c,d] i := by
  have h : qp a b c d =
      a • basisQ 0 + b • basisQ 1 + c • basisQ 2 + d • basisQ 3 := by
    simp [qp,basisQ_apply,Algebra.smul_def]
  simp only [h,map_add,map_smul,Basis.repr_self]
  fin_cases i <;> simp

lemma twice_ofQuad (a b c d : ℤ) :
    2 * algebraMap O K (ofQuad (a,b,c,d)) = qp (2*a+c) (2*b+d) c d := by
  rw [ofQuad_val,qp,phi]
  push_cast
  ring

lemma ofQuad_inj : Function.Injective ofQuad := by
  rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ he
  have eq := congrArg (fun x => 2 * algebraMap O K x) he
  change 2 * algebraMap O K (ofQuad (a,b,c,d)) = 2 * algebraMap O K (ofQuad (e,f,g,h)) at eq
  rw [twice_ofQuad,twice_ofQuad] at eq
  have hi (i : Fin 4) :
      ![2*(a:ℚ)+c,2*(b:ℚ)+d,c,d] i = ![2*(e:ℚ)+g,2*(f:ℚ)+h,g,h] i := by
    rw [← qp_repr,← qp_repr,eq]
  have h₁ : (c:ℚ)=g := hi 2
  have h₂ : (d:ℚ)=h := hi 3
  have h₃ : 2*(a:ℚ)+c = 2*(e:ℚ)+g := hi 0
  have h₄ : 2*(b:ℚ)+d = 2*(f:ℚ)+h := hi 1
  exact Prod.ext (Int.cast_injective (α:=ℚ) (by linarith))
    (Prod.ext (Int.cast_injective (α:=ℚ) (by linarith))
      (Prod.ext (Int.cast_injective h₁) (Int.cast_injective h₂)))

def mat (a b c d : ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  !![a,5*d,5*c,5*b; b,a,5*d,5*c; c,b,a,5*d; d,c,b,a]

lemma qp_next (a b c d : ℚ) : qp a b c d * t = qp (5*d) a b c := by
  unfold qp
  push_cast
  linear_combination (d:K)*quart

set_option maxHeartbeats 600000 in
lemma mul_matrix (a b c d : ℚ) :
    Algebra.leftMulMatrix basisQ (qp a b c d) = mat a b c d := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul,basisQ_apply]
  fin_cases j <;> norm_num only [Fin.val_zero,Fin.val_one, Fin.val_ofNat,
    pow_succ,pow_zero,mul_one,← mul_assoc,qp_next,qp_repr] <;>
    fin_cases i <;> simp [mat]

set_option maxHeartbeats 1200000 in
lemma qp_norm (a b c d : ℚ) :
    Algebra.norm ℚ (qp a b c d) =
    (a^2+5*c^2-10*b*d)^2-5*(2*a*c-b^2-5*d^2)^2 := by
  rw [Algebra.norm_eq_matrix_det basisQ,mul_matrix,Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply]
  norm_num [mat, Fin.succAbove, Fin.succ, Fin.castSucc]
  ring

lemma norm_two : Algebra.norm ℤ (2:O) = 16 := by
  have hb := Algebra.norm_algebraMap (S:=O) (2:ℤ)
  rw [RingOfIntegers.rank,rank] at hb
  norm_num at hb
  exact hb

set_option maxHeartbeats 600000 in
lemma norm_eq (v : Quad) : Algebra.norm ℤ (ofQuad v) = normForm v := by
  rcases v with ⟨a,b,c,d⟩
  apply Int.cast_injective (α:=ℚ)
  rw [Algebra.coe_norm_int]
  have hn : Algebra.norm ℚ (2:K) = 16 := by
    simpa only [map_ofNat,rank,show (2:ℚ)^4 = 16 by norm_num] using
      Algebra.norm_algebraMap (S:=K) (2:ℚ)
  have h := congrArg (Algebra.norm ℚ) (twice_ofQuad a b c d)
  rw [map_mul,hn,qp_norm] at h
  change Algebra.norm ℚ (algebraMap O K (ofQuad (a,b,c,d))) = _
  simp only [normForm]
  push_cast
  linear_combination h / 16

theorem prime_of_good {v : Quad} (hv : good v) : Prime (ofQuad v) := by
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [Ideal.absNorm_span_singleton,norm_eq]
  exact (Nat.prime_iff.mp hv).irreducible

end Quartic5.Field
end
