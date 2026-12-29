import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Cards.Factors
import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Mark

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Cards
open RTree Polynomial
open scoped Classical

/-- Coefficient embedding used only to compare the integral factors with ordinary U. -/
def liftQ : ℤ[X] →+* ℚ[X] := mapRingHom (Int.castRingHom ℚ)

theorem liftQ_inj : Function.Injective liftQ :=
  Polynomial.map_injective _ Int.cast_injective

@[simp] theorem liftQ_X : liftQ X = X := Polynomial.map_X _

@[simp] theorem liftQ_C (a : ℤ) : liftQ (C a) = C (a : ℚ) :=
  Polynomial.map_C _

namespace Params
variable (t : Params)

/-- The geometric specialization p_i = a(b-a)^(i-1). -/
def ev : R →+* ℚ :=
  (MvPolynomial.aeval (fun i : ℕ => (t.a : ℚ) * ((t.b : ℚ) - t.a) ^ (i - 1))).toRingHom

theorem ev_p (i : ℕ) : t.ev (p i) = (t.a : ℚ) * ((t.b : ℚ) - t.a) ^ (i - 1) := by
  simp [ev, p]

def value (f : R[X]) : ℚ := (f.map t.ev).eval ((t.b : ℚ) - t.a)

@[simp] theorem value_X : t.value X = (t.b : ℚ) - t.a := by simp [value]
@[simp] theorem value_C (r : R) : t.value (C r) = t.ev r := by simp [value]
@[simp] theorem value_one : t.value 1 = 1 := by simp [value]
@[simp] theorem value_zero : t.value 0 = 0 := by simp [value]
@[simp] theorem value_mul (f g : R[X]) : t.value (f * g) = t.value f * t.value g := by
  simp [value]
@[simp] theorem value_add (f g : R[X]) : t.value (f + g) = t.value f + t.value g := by
  simp [value]

theorem ev_closeX (f : R[X]) :
    t.ev (closeP (X * f)) = (t.a : ℚ) * t.value f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [mul_add, map_add, map_add, hf, hg, value_add, mul_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_succ', closeP_C_mul_X_pow,
      map_mul, ev_p, Nat.add_sub_cancel, value_mul, value_C]
    simp only [value, Polynomial.map_pow, map_X, eval_pow, eval_X]
    ring

theorem value_prod_aux (s : Multiset RTree)
    (h : ∀ x ∈ s, t.value x.D = (t.b : ℚ) ^ x.order) :
    t.value (s.map D).prod = (t.b : ℚ) ^ total s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, value_mul, h x (by simp),
      ih (fun y hy => h y (by simp [hy])), total_cons, pow_add]

theorem value_D (x : RTree) : t.value x.D = (t.b : ℚ) ^ x.order := by
  induction x using RTree.induction with
  | h s ih =>
    rw [D_eq, value_add, value_C, ← closeP_L, L_eq, children_node, ev_closeX, value_mul,
      value_X, value_prod_aux t s ih, order_node, pow_succ]
    ring

theorem value_prod (s : Multiset RTree) :
    t.value (s.map D).prod = (t.b : ℚ) ^ total s :=
  t.value_prod_aux s (fun x _ => t.value_D x)

theorem ev_U (x : RTree) : t.ev x.U = (t.a : ℚ) * (t.b : ℚ) ^ total x.children := by
  rw [← closeP_L, L_eq, ev_closeX, value_prod]

theorem ev_prod_aux (s : Multiset RTree)
    (h : ∀ x ∈ s, x.D.map t.ev = liftQ (t.branch x)) :
    (s.map D).prod.map t.ev = liftQ (t.bag s) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.map_mul,
      h x (by simp), ih (fun y hy => h y (by simp [hy])), bag_cons, map_mul]

theorem ev_D (x : RTree) : x.D.map t.ev = liftQ (t.branch x) := by
  induction x using RTree.induction with
  | h s ih =>
    rw [D_eq, L_eq, Polynomial.map_add, Polynomial.map_mul, map_X,
      map_C, ev_U, children_node, ev_prod_aux t s ih, branch_node, map_add, map_mul liftQ,
      liftQ_X, liftQ_C, Int.cast_mul, Int.cast_pow]

theorem ev_prod (s : Multiset RTree) : (s.map D).prod.map t.ev = liftQ (t.bag s) :=
  t.ev_prod_aux s (fun x _ => t.ev_D x)

theorem ev_L (x : RTree) : x.L.map t.ev = X * liftQ (t.bag x.children) := by
  rw [L_eq, Polynomial.map_mul, map_X, ev_prod]

/-- Differentiate ordinary U before specializing the block variables. -/
def mark (u : R) : ℚ[X] :=
  ∑ i ∈ u.vars, C (t.ev (MvPolynomial.pderiv i u)) * X ^ i

@[simp] theorem mark_coeff (u : R) (i : ℕ) :
    (t.mark u).coeff i = t.ev (MvPolynomial.pderiv i u) := by
  rw [mark, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases h : i ∈ u.vars
  · simp [h]
  simp [h, MvPolynomial.pderiv_eq_zero_of_notMem_vars h]

/-- Terms whose marked component avoids the host of s. -/
def avoid (s : Multiset RTree) : ℚ[X] := t.mark (node s).U - X * liftQ (t.bag s)

theorem mark_node (s : Multiset RTree) :
    t.mark (node s).U = X * liftQ (t.bag s) + t.avoid s := by
  unfold avoid
  ring

theorem avoid_coeff (s : Multiset RTree) (i : ℕ) :
    (t.avoid s).coeff i = (t.a : ℚ) * t.value (dcoeff i (s.map D).prod) := by
  have h := t.ev_L (node s)
  rw [children_node] at h
  rw [avoid, coeff_sub, mark_coeff, ← h, coeff_map, ← closeP_L,
    pderiv_closeP, map_add, add_sub_cancel_left, L_eq, children_node, dcoeff_mul,
    dcoeff_X, zero_mul, zero_add, ev_closeX]

@[simp] theorem avoid_zero : t.avoid 0 = 0 := by
  ext i
  simp [avoid_coeff]

theorem avoid_add (s u : Multiset RTree) :
    t.avoid (s + u) =
      C ((t.b : ℚ) ^ total u) * t.avoid s + C ((t.b : ℚ) ^ total s) * t.avoid u := by
  ext i
  rw [coeff_add, coeff_C_mul, coeff_C_mul, avoid_coeff, avoid_coeff, avoid_coeff,
    Multiset.map_add, Multiset.prod_add, dcoeff_mul, value_add, value_mul, value_mul,
    value_prod, value_prod]
  ring

theorem avoid_singleton (s : Multiset RTree) :
    t.avoid {node s} =
      C (t.b : ℚ) * t.avoid s + C (t.a : ℚ) * (X * liftQ (t.bag s)) := by
  ext i
  rw [coeff_add, coeff_C_mul, coeff_C_mul, avoid_coeff, Multiset.map_singleton,
    Multiset.prod_singleton, D_eq, map_add, dcoeff_C, value_add, value_C,
    ← mark_coeff, mark_node, coeff_add, L_eq, children_node, dcoeff_mul, dcoeff_X,
    zero_mul, zero_add, value_mul, value_X, avoid_coeff]
  ring

end Params
end StanleyRed.Cards
