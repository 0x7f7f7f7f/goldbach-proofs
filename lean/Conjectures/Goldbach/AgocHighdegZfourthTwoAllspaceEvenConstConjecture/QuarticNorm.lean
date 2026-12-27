import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.PureRing

noncomputable section
open Polynomial NumberField Module
open scoped Classical
namespace Qrt2.Field

def mat (a b c d : ℤ) : Matrix (Fin 4) (Fin 4) ℚ :=
 !![(a:ℚ),2*d,2*c,2*b; b,a,2*d,2*c; c,b,a,2*d; d,c,b,a]

set_option maxHeartbeats 2500000 in
lemma matNorm (a b c d : ℤ) : (mat a b c d).det = (normForm (a,b,c,d) : ℚ) := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  norm_num [mat,normForm,Fin.succAbove]
  ring

set_option maxHeartbeats 5000000 in
lemma lin_matrix (a b c d : ℤ) :
    Algebra.leftMulMatrix basisQ (algebraMap O K (ofTriple (a,b,c,d))) = mat a b c d := by
  simp only [ofTriple_def,map_add,map_pow,map_mul,map_intCast]
  rw [show algebraMap O K root = t from rfl,mul_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [mat,compMatrix,pow_succ, Matrix.mul_apply, Matrix.intCast_apply,
      Matrix.one_apply, Fin.sum_univ_four] <;> ring

lemma norm_eq (v : Triple) : Algebra.norm ℤ (ofTriple v) = normForm v := by
  rcases v with ⟨a,b,c,d⟩
  apply Int.cast_injective (α:=ℚ)
  rw [Algebra.coe_norm_int,Algebra.norm_eq_matrix_det basisQ]
  exact (congrArg Matrix.det (lin_matrix a b c d)).trans (matNorm _ _ _ _)

end Qrt2.Field
end

namespace Qrt2
open Field

theorem norm_prod (x y : Triple) : normForm (prod x y) = normForm x * normForm y := by
  rw [← norm_eq,← norm_eq,← norm_eq,ofTriple_mul,map_mul]

theorem norm_ne {x : Triple} (hx : x ≠ 0) : normForm x ≠ 0 := by
  rw [← norm_eq,Ne,Algebra.norm_eq_zero_iff]
  exact fun h => hx (ofTriple_inj (h.trans (map_zero ofTriple).symm))


theorem inverse_exists {x : Triple} (hx : (normForm x).natAbs = 1) :
    ∃ y, prod y x = one ∧ (normForm y).natAbs = 1 := by
  suffices ∃ y, prod y x = one by
    obtain ⟨y,hy⟩ := this
    have h := congrArg (fun u => (normForm u).natAbs) hy
    exact ⟨y,hy,by simpa [norm_prod,Int.natAbs_mul,hx] using h⟩
  rcases Int.natAbs_eq_iff.mp hx with h|h
  · exact ⟨inverseNumerator x, by rw [inv_num,h]; rfl⟩
  · refine ⟨prod (-one) (inverseNumerator x), ?_⟩
    rw [prod_assoc,inv_num,h]
    decide

def Hit (z : Triple) : Prop := ∃ x y : Triple, good x ∧ good y ∧ x+y=z
lemma prod_good {u x : Triple} (hu : (normForm u).natAbs = 1)
    (hx : good x) : good (prod u x) := by
  simpa [good,norm_prod,Int.natAbs_mul,hu] using hx

theorem hit_of_edge {u x y z : Triple} (hu : (normForm u).natAbs = 1)
    (hx : good x) (hy : good y) (hd : x-y=prod u z) : Hit z := by
  obtain ⟨v,hv,hn⟩ := inverse_exists hu
  refine ⟨prod v x, -(prod v y), prod_good hn hx,
    (good_neg _).mpr (prod_good hn hy), ?_⟩
  rw [← sub_eq_add_neg, ← prod_sub, hd, ← prod_assoc, hv, one_prod]


end Qrt2
