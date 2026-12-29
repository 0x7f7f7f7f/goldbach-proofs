import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Polynomials
import Mathlib.Algebra.MvPolynomial.PDeriv

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

/-! Closing a marked component and differentiating with respect to a block size. -/
noncomputable section
namespace StanleyRed
open Polynomial

/-- Linear completion. The unused index 0 makes the map total. -/
def closeP : R[X] →ₗ[R] R := lsum (fun n => LinearMap.mulRight R (p n))

@[simp] theorem closeP_C_mul_X_pow (a : R) (n : ℕ) :
    closeP (C a * X ^ n) = a * p n := by
  rw [C_mul_X_pow_eq_monomial, closeP, lsum_apply, sum_monomial_index _ _ (by simp)]
  rfl

@[simp] theorem closeP_X_pow (n : ℕ) : closeP (X ^ n) = p n := by
  simpa using closeP_C_mul_X_pow 1 n

theorem closeP_C_mul (a : R) (f : R[X]) : closeP (C a * f) = a * closeP f := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

theorem closeP_sum (f : R[X]) {n : ℕ} (hn : f.natDegree < n) :
    closeP f = ∑ i ∈ Finset.range n, f.coeff i * p i := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow' _ hn]
  simp only [map_sum, closeP_C_mul_X_pow]

/-- Act on the block variables, leaving the open variable untouched. -/
def dcoeff (j : ℕ) : R[X] →ₗ[ℚ] R[X] :=
  lsum (fun i => ((monomial i : R →ₗ[R] R[X]).restrictScalars ℚ).comp
    (MvPolynomial.pderiv j).toLinearMap)

theorem dcoeff_monomial (j n : ℕ) (a : R) :
    dcoeff j (monomial n a) = monomial n (MvPolynomial.pderiv j a) := by
  rw [dcoeff, lsum_apply, sum_monomial_index _ _ (by simp)]
  rfl

@[simp] theorem coeff_dcoeff (j : ℕ) (f : R[X]) (i : ℕ) :
    (dcoeff j f).coeff i = MvPolynomial.pderiv j (f.coeff i) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, coeff_add, coeff_add, map_add, hf, hg]
  | monomial n a =>
    rw [dcoeff_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
      coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split <;> simp

@[simp] theorem dcoeff_C (j : ℕ) (a : R) :
    dcoeff j (C a) = C (MvPolynomial.pderiv j a) := by
  ext i : 2
  rw [coeff_dcoeff, coeff_C, coeff_C]
  split <;> simp

@[simp] theorem dcoeff_one (j : ℕ) : dcoeff j 1 = 0 := by
  simpa using dcoeff_C j 1

@[simp] theorem dcoeff_X (j : ℕ) : dcoeff j X = 0 := by
  ext i : 2
  rw [coeff_dcoeff, coeff_X]
  split <;> simp

theorem dcoeff_mul (j : ℕ) (f g : R[X]) :
    dcoeff j (f * g) = dcoeff j f * g + f * dcoeff j g := by
  ext i : 2
  rw [coeff_dcoeff, coeff_mul, map_sum, coeff_add, coeff_mul, coeff_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coeff_dcoeff, coeff_dcoeff, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm (g.coeff _)]

theorem pderiv_closeP (j : ℕ) (f : R[X]) :
    MvPolynomial.pderiv j (closeP f) = f.coeff j + closeP (dcoeff j f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, map_add, map_add, map_add, coeff_add, hf, hg]
    abel
  | monomial n a =>
    rw [dcoeff_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
      closeP_C_mul_X_pow, closeP_C_mul_X_pow, coeff_C_mul_X_pow, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, mul_comm (p n)]
    by_cases h : j = n
    · subst j
      simp [p]
    · simp [h, p, MvPolynomial.pderiv_X_of_ne (Ne.symm h)]

namespace RTree

@[simp] theorem L_coeff_zero (x : RTree) : x.L.coeff 0 = 0 := by
  rw [L_eq, mul_comm, coeff_mul_X_zero]

theorem closeP_L (x : RTree) : closeP x.L = x.U := by
  rw [closeP_sum x.L (show x.L.natDegree < x.order+1 by rw [L_degree]; omega),
    Finset.sum_range_succ', L_coeff_zero, zero_mul, add_zero,
    ← Finset.sum_range_reflect, U, complete]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := Finset.mem_range.mp hi
  rw [show x.order-1-i+1 = x.order-i by omega, L, coeff_reflect, revAt_le (by omega),
    Nat.sub_sub_self h.le, mul_comm]
  rfl

theorem dcoeff_D_high (x : RTree) {j : ℕ} (h : x.order < j) :
    dcoeff j x.D = 0 := by
  induction x using RTree.induction with
  | h s ih =>
    have hl : dcoeff j (node s).L = 0 := by
      rw [L_eq, children_node, dcoeff_mul, dcoeff_X, zero_mul, zero_add]
      have ha : ∀ t : Multiset RTree, (∀ y ∈ t, dcoeff j y.D = 0) →
          dcoeff j (t.map D).prod = 0 := by
        intro t
        induction t using Multiset.induction_on with
        | empty => simp
        | cons y t ht =>
          intro hy
          rw [Multiset.map_cons, Multiset.prod_cons, dcoeff_mul,
            hy y (by simp), ht (fun z hz => hy z (by simp [hz]))]
          simp
      rw [ha s (fun y hy => ih y hy ((child_lt (x:=node s) (by simpa)).trans h)), mul_zero]
    rw [D_eq, map_add, hl, zero_add, dcoeff_C, ← closeP_L, pderiv_closeP,
        hl, map_zero, add_zero, coeff_eq_zero_of_natDegree_lt (by rw [L_degree]; exact h),
        map_zero]

theorem dcoeff_L_high (x : RTree) {j : ℕ} (h : ∀ y ∈ x.children, y.order < j) :
    dcoeff j x.L = 0 := by
  rw [L_eq, dcoeff_mul, dcoeff_X, zero_mul, zero_add]
  suffices dcoeff j (x.children.map D).prod = 0 by rw [this, mul_zero]
  generalize x.children = s at *
  induction s using Multiset.induction_on with
  | empty => simp
  | cons y t ht =>
    rw [Multiset.map_cons, Multiset.prod_cons, dcoeff_mul,
      y.dcoeff_D_high (h y (by simp)), ht (fun z hz => h z (by simp [hz]))]
    simp

theorem pderiv_U_high (x : RTree) {j : ℕ} (h : ∀ y ∈ x.children, y.order < j) :
    MvPolynomial.pderiv j x.U = x.L.coeff j := by
  rw [← closeP_L, pderiv_closeP, dcoeff_L_high x h, map_zero, add_zero]

end RTree
end StanleyRed
