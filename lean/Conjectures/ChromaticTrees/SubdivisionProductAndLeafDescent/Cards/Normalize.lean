import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Cards.Eval
import Mathlib.Tactic.NormNum

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Cards
open RTree Polynomial
open scoped Classical

namespace Third

/-- Convert an integral specialization in x back to the univariate invariant in z.
The polynomial indeterminate is called X in both coordinate systems. -/
def normal (n : ℕ) (f : ℚ[X]) : ℚ[X] := C ((1 / 3 : ℚ) ^ n) * f.comp (C 3 * X)

theorem third_power (m : ℕ) : ((1 / 3 : ℚ) ^ m) * 3 ^ m = 1 := by
  rw [← mul_pow, show (1 / 3 : ℚ) * 3 = 1 by norm_num [cards], one_pow]

theorem normal_coeff (n : ℕ) (f : ℚ[X]) (i : ℕ) :
    (normal n f).coeff i = (1 / 3 : ℚ) ^ n * (3 ^ i * f.coeff i) := by
  rw [normal, coeff_C_mul]
  congr 1
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [add_comp, coeff_add, hf, hg, coeff_add, mul_add]
  | monomial m c =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← map_pow,
      ← mul_assoc, ← map_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split
    · next h => rw [h,mul_comm]
    rw [mul_zero]

theorem normal_inj (n : ℕ) : Function.Injective (normal n) := by
  intro f g eq
  ext i
  have h := congrArg (fun p : ℚ[X] => p.coeff i) eq
  rw [normal_coeff,normal_coeff] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num [cards] : (3 : ℚ) ≠ 0))
    (mul_left_cancel₀ (pow_ne_zero _ (by norm_num [cards] : (1 / 3 : ℚ) ≠ 0)) h)

theorem normal_degree (n : ℕ) (f : ℚ[X]) : (normal n f).natDegree = f.natDegree := by
  rw [normal, natDegree_C_mul (pow_ne_zero _ (by norm_num [cards] : (1 / 3 : ℚ) ≠ 0)),
    natDegree_comp, natDegree_C_mul (by norm_num [cards]), natDegree_X, Nat.mul_one]

theorem normal_add (n : ℕ) (f g : ℚ[X]) : normal n (f + g) = normal n f + normal n g := by
  rw [normal, normal, normal, add_comp, mul_add]

theorem normal_mul (n m : ℕ) (f g : ℚ[X]) :
    normal (n + m) (f * g) = normal n f * normal m g := by
  rw [normal, normal, normal, mul_comp, pow_add, map_mul]
  ring

theorem normal_X : normal 1 X = X := by
  rw [normal, X_comp, pow_one, ← mul_assoc, ← map_mul, show (1 / 3 : ℚ) * 3 = 1 by norm_num [cards],
    C_1, one_mul]

theorem normal_C (m : ℕ) (q : ℚ) : normal m (C q) = C ((1 / 3 : ℚ) ^ m * q) := by
  rw [normal,C_comp,map_mul]

theorem normal_weight (m n : ℕ) (f : ℚ[X]) : normal (m + n) (C (3 ^ m) * f) = normal n f := by
  rw [normal_mul, normal_C, third_power, C_1, one_mul]

/-- Exact A at boundary weight 2/3, defined entirely by ordinary U. -/
def A (n : ℕ) (u : R) := normal n (cards.mark u)

theorem A_coeff (n : ℕ) (u : R) (i : ℕ) :
    (A n u).coeff i = (1 / 3 : ℚ) ^ n * (3 ^ i * cards.ev (MvPolynomial.pderiv i u)) := by
  rw [A,normal_coeff,Params.mark_coeff]

theorem cards_eval (i : ℕ) : cards.ev (p i) = 2 := by
  rw [Params.ev_p]
  have h : ((cards.b : ℚ) - cards.a) = 1 := by norm_num [cards]
  rw [h,one_pow,mul_one]
  norm_num [cards]

def Q (s : Multiset RTree) : ℚ[X] := normal (total s) (liftQ (cards.bag s))

def F (s : Multiset RTree) : ℚ[X] := X * Q s

def B (s : Multiset RTree) : ℚ[X] := normal (total s + 1) (cards.avoid s)

def card (x : RTree) : ℚ[X] := A x.order x.U

theorem total_add (s t : Multiset RTree) : total (s+t) = total s + total t := by
  simp [total, Multiset.sum_add]

theorem Q_inj : Function.Injective Q := by
  intro s t e
  have h (u : Multiset RTree) : (Q u).natDegree = total u := by
    rw [Q,normal_degree]
    exact ((cards.bag_monic u).natDegree_map (Int.castRingHom ℚ)).trans (cards.bag_degree u)
  have ht : total s = total t := (h s).symm.trans ((congrArg natDegree e).trans (h t))
  rw [Q,Q,ht] at e
  exact cards.bag_injective (liftQ_inj (normal_inj _ e))

theorem F_inj : Function.Injective F := by
  intro s t e
  exact Q_inj (mul_left_cancel₀ X_ne_zero e)

theorem Q_add (s t : Multiset RTree) : Q (s + t) = Q s * Q t := by
  rw [Q,Q,Q,total_add,Params.bag_add,map_mul,normal_mul]

theorem Q_singleton (s : Multiset RTree) :
    Q {node s} = C (2/3) + F s := by
  have ht : total ({node s} : Multiset RTree) = 1 + total s := by
    simp [total, Nat.add_comm]
  rw [Q, ht, Params.bag, Multiset.map_singleton, Multiset.prod_singleton, Params.branch_node,
    map_add, map_mul, liftQ_C, liftQ_X, normal_add, normal_mul, normal_X, normal_C]
  rw [F, Q, add_comm]
  congr 2
  rw [pow_add, pow_one, Int.cast_mul, Int.cast_pow, show (cards.a : ℚ) = 2 by norm_num [cards],
    show (cards.b : ℚ) = 3 by norm_num [cards]]
  calc
    _ = (1 / 3 : ℚ) * 2 * ((1 / 3)^total s * 3^total s) := by ring
    _ = _ := by rw [third_power, mul_one]; norm_num

theorem B_add (s t : Multiset RTree) : B (s+t) = B s + B t := by
  rw [B,B,B,Params.avoid_add, normal_add, total_add, show (cards.b : ℚ) = 3 by norm_num [cards]]
  rw [show total s + total t + 1 = total s + (total t + 1) by omega,
    normal_weight (total s), show total s + (total t + 1) = total t + (total s + 1) by omega,
    normal_weight]

theorem card_node (s : Multiset RTree) : card (node s) = F s + B s := by
  rw [card,A, Params.mark_node, order_node, normal_add, B,F,Q, Nat.add_comm,
    normal_mul, normal_X]

theorem B_singleton (s : Multiset RTree) :
    B {node s} = card (node s) - C (1 / 3) * F s := by
  have ht : total ({node s} : Multiset RTree) + 1 = 1 + (total s + 1) := by
    simp [total, Nat.add_comm]
  rw [B, ht, Params.avoid_singleton, normal_add, normal_mul, normal_mul,
    normal_C, normal_C, show (cards.b : ℚ) = 3 by norm_num [cards], show (cards.a : ℚ) = 2 by norm_num [cards],
    pow_one, show (1 / 3 : ℚ) * 3 = 1 by norm_num [cards], C_1, one_mul, card_node, B, F, Q,
    Nat.add_comm (total s), normal_mul, normal_X]
  rw [show (1 / 3 : ℚ) * 2 = 1 - 1 / 3 by norm_num [cards], map_sub,C_1]
  ring

theorem card_of_U {x y : RTree} (h : x.U = y.U) : card x = card y := by
  have he := congrArg cards.ev h
  rw [Params.ev_U,Params.ev_U] at he
  have hm : total x.children = total y.children :=
    (pow_right_inj₀ (by norm_num [cards] : 0 < (cards.b : ℚ)) (by norm_num [cards])).mp
      (mul_left_cancel₀ (by norm_num [cards] : (cards.a : ℚ) ≠ 0) he)
  have ho : x.order = y.order := by
    rw [← node_children x, ← node_children y, order_node, order_node, hm]
  rw [card,card,h,ho]

end Third
end StanleyRed.Cards
