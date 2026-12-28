import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace UnitDisc
open Filter Topology

open Polynomial in
theorem scaled {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (w : Fin (p-1) → K) (t d r : K) (ht : t ≠ 0) :
    Polynomial.eval r (Polynomial.derivative ((Polynomial.X : Polynomial K)^p +
      (∑ i : Fin (p-1), Polynomial.C (t * w i) * Polynomial.X^(p-1-i.val)) +
      Polynomial.C d)) / t =
    ∑ i : Fin (p-1), ((p-1-i.val : ℕ):K)*(w i)*r^(p-2-i.val) := by
  rw [map_add, map_add, derivative_X_pow, CharP.cast_eq_zero K p, map_zero, zero_mul,
    zero_add, derivative_C, add_zero, derivative_sum, eval_finsetSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [derivative_C_mul_X_pow, eval_mul, eval_C, eval_pow, eval_X,
    show p - 1 - i.val - 1 = p - 2 - i.val by omega, div_eq_iff ht]
  ring

open Polynomial in
theorem disc {K : Type} [Field K] (p : ℕ) (P : Polynomial K) (r : Fin p → K)
    (hr : P = ∏ i, (Polynomial.X - Polynomial.C (r i))) :
    (∏ i, ∏ j ∈ Finset.univ.erase i, (r i-r j)) =
    ∏ i, Polynomial.eval (r i) (Polynomial.derivative P) := by
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [hr, ← Finset.mul_prod_erase _ _ hi, derivative_mul, derivative_X_sub_C]
  simp [eval_prod]

end UnitDisc
