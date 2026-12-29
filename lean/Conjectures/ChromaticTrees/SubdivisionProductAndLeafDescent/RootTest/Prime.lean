import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.RootTest.Valid
import Mathlib.RingTheory.Polynomial.Basic

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.RootTest
open RTree Polynomial
open scoped Classical

/-- A triangular translation in p_b, with polynomial shift in the open variable. -/
def translate (b : ℕ) (T : R[X]) : R →ₐ[ℚ] R[X] :=
  MvPolynomial.aeval (fun i => if i = b then C (p i) + T else C (p i))

def shift (b : ℕ) (T : R[X]) : R[X] →+* R[X] :=
  eval₂RingHom (translate b T).toRingHom X

theorem shift_C (b : ℕ) (T : R[X]) (a : R) : shift b T (C a) = translate b T a :=
  eval₂_C _ _

theorem shift_X (b : ℕ) (T : R[X]) : shift b T X = X := eval₂_X _ _

theorem shift_p (b : ℕ) (T : R[X]) (i : ℕ) :
    shift b T (C (p i)) = if i = b then C (p i) + T else C (p i) := by
  rw [shift_C]
  exact MvPolynomial.aeval_X _ _

theorem shift_constant (b : ℕ) (T : R[X]) (a : ℚ) :
    shift b T (C (MvPolynomial.C a)) = C (MvPolynomial.C a) := by
  rw [shift_C, ← MvPolynomial.algebraMap_eq]
  exact (translate b T).commutes a

theorem shift_below {b : ℕ} {r : R} (h : Below b r) (T : R[X]) :
    shift b T (C r) = C r := by
  have he : (translate b T).comp (subst b 0) =
      (CAlgHom : R →ₐ[ℚ] R[X]).comp (subst b 0) := by
    apply MvPolynomial.algHom_ext
    intro i
    change translate b T (subst b _ (p i)) = C (subst b _ (p i))
    by_cases hi : i = b
    · subst i
      rw [subst_at,map_zero,map_zero]
    rw [subst_ne _ hi,← shift_C,shift_p,ite_eq_right hi]
  have he' := DFunLike.congr_fun he r
  change translate b T (subst b 0 r) = C (subst b 0 r) at he'
  rw [h.subst_eq] at he'
  exact (shift_C _ _ _).trans he'

theorem shift_fixed {b : ℕ} {S : R[X]} (h : ∀ i, Below b (S.coeff i)) (T : R[X]) :
    shift b T S = S := by
  conv_lhs => rw [S.as_sum_range_C_mul_X_pow,map_sum]
  conv_rhs => rw [S.as_sum_range_C_mul_X_pow]
  exact Finset.sum_congr rfl (fun i _ => by rw [map_mul,shift_below (h i),map_pow,shift_X])

theorem shift_cancel {b : ℕ} {S T : R[X]} (h : ∀ i, Below b (S.coeff i)) (he : T + S = 0) :
    (shift b T).comp (shift b S) = RingHom.id _ := by
  refine Polynomial.ringHom_ext' ?_ (by simp [shift_X])
  apply MvPolynomial.ringHom_ext
  · intro a
    change shift b T (shift b S (C (MvPolynomial.C a))) = C (MvPolynomial.C a)
    rw [shift_constant,shift_constant]
  intro i
  change shift b T (shift b S (C (p i))) = C (p i)
  rw [shift_p]
  split
  · rename_i hi
    rw [map_add,shift_fixed h,shift_p,ite_eq_left hi,add_assoc,he,add_zero]
  rename_i hi
  rw [shift_p,ite_eq_right hi]

/-- Every checked factor is the image of its largest block variable under
an automorphism of the original polynomial ring. -/
theorem Top.prime {b : ℕ} {Q : R[X]} (h : Top b Q) : Prime Q := by
  obtain ⟨T,hT,rfl⟩ := h
  have hn : ∀ i, Below b ((-T).coeff i) := by
    intro i φ hφ
    rw [coeff_neg,map_neg,hT i φ hφ]
  let e := RingEquiv.ofRingHom (shift b T) (shift b (-T))
    (shift_cancel hn (add_neg_cancel _)) (shift_cancel hT (neg_add_cancel _))
  have he : e (C (p b)) = C (p b) + T := by
    change shift b T (C (p b)) = _
    rw [shift_p,ite_eq_left rfl]
  rw [← he,MulEquiv.prime_iff e,Polynomial.prime_C_iff]
  exact MvPolynomial.prime_X

theorem Valid.factor_prime {b : ℕ} {E : R[X]} (h : Valid b E) : Prime (factor E) := h.top.prime

theorem D_prime (x : RTree) : Prime x.D := by
  rw [← factor_tree]
  exact (valid_tree x).factor_prime

end StanleyRed.RootTest
