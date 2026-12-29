import Conjectures.LanglandsBridges.TenParameterContactChart.Probe
import Mathlib.Algebra.DualNumber

noncomputable section
open scoped Classical
open MvPolynomial
namespace TC

variable {I A : Type*} [CommRing A]

-- The dual number evaluation extracts the first two coefficients without
-- any grading or positivity hypotheses.
def linear (i : I) : MvPolynomial I A →ₐ[A] DualNumber A := probe i DualNumber.eps

theorem linear_X (i j : I) :
    linear i (X j : MvPolynomial I A) = if i = j then DualNumber.eps else 0 :=
  probe_X _ _ _

theorem linear_C (i : I) (r : A) : linear i (C r) = TrivSqZeroExt.inl r := by
  rw [linear,probe,aeval_C]
  rfl

theorem linear_fst (i : I) (p : MvPolynomial I A) :
    (linear i p).fst = constantCoeff p := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [linear_C,TrivSqZeroExt.fst_inl,constantCoeff_C]
  | add p q hp hq => rw [map_add,TrivSqZeroExt.fst_add,hp,hq,map_add]
  | mul_X p j hp =>
    rw [map_mul,TrivSqZeroExt.fst_mul,hp,linear_X,map_mul,constantCoeff_X]
    split <;> rfl

theorem linear_snd (i : I) (p : MvPolynomial I A) :
    (linear i p).snd = p.coeff (Finsupp.single i 1) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [linear_C,TrivSqZeroExt.snd_inl,coeff_C_of_ne_zero (by simp)]
  | add p q hp hq =>
    rw [map_add,TrivSqZeroExt.snd_add,hp,hq,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  | mul_X p j _ =>
    rw [map_mul,DualNumber.snd_mul,linear_fst,linear_X,coeff_mul_X']
    by_cases h : i = j
    · subst j
      simp [constantCoeff_eq]
    · simp [h,Ne.symm h]

theorem coeff_single_mul (i : I) (p q : MvPolynomial I A) :
    (p*q).coeff (Finsupp.single i 1) =
      constantCoeff p * q.coeff (Finsupp.single i 1) +
      p.coeff (Finsupp.single i 1) * constantCoeff q := by
  rw [← linear_snd,map_mul,DualNumber.snd_mul,linear_fst,linear_fst,linear_snd,linear_snd]

end TC
