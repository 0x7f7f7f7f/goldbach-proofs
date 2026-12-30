import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Defs

section
namespace Arc81

theorem two {k : Type} [Field k] (a : k) (p q : Polynomial k)
    (hp : p.coeff 0 = 0) (hq : q.coeff 0 = 0) :
    (Polynomial.C a * p * q).coeff 2 = a * p.coeff 1 * q.coeff 1 ∧
    (Polynomial.C a * p * q).coeff 3 =
      a * p.coeff 2 * q.coeff 1 + a * p.coeff 1 * q.coeff 2 := by
  constructor <;>
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] <;>
    simp [Finset.sum_range_succ, Polynomial.coeff_C_mul, hp, hq, add_comm]

end Arc81
end

section
namespace Arc81
open Polynomial
theorem three {k : Type} [Field k] (a : k) (p q r : Polynomial k)
    (hp : p.coeff 0 = 0) (hq : q.coeff 0 = 0) (hr : r.coeff 0 = 0) :
    (C a * p * q * r).coeff 2 = 0 ∧
    (C a * p * q * r).coeff 3 = a * p.coeff 1 * q.coeff 1 * r.coeff 1 := by
  have he := (two a p q hp hq).1
  constructor <;> rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] <;>
    simp [Finset.sum_range_succ, he, mul_coeff_one, coeff_C_mul, hp, hq, hr]
end Arc81
end

section
namespace Arc81

theorem cancel {k I : Type} [Field k] [Fintype I] (B : I → I → k) (v w : I → k)
    (h : ∀ i, ∑ j, (B i j + B j i) * v j = 0) :
    (∑ i, ∑ j, (B i j * w i * v j + B i j * v i * w j)) = 0 := by
  have hs : (∑ i, ∑ j, B i j * v i * w j) = ∑ j, ∑ i, B i j * v i * w j :=
    Finset.sum_comm
  simp only [Finset.sum_add_distrib]
  rw [hs, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← zero_mul (w i), ← h i, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_mul, add_mul, mul_right_comm (B i j) (w i) (v j)]

end Arc81
end

theorem Conjectures.LanglandsBridges.DanusStationaryPolarCubicArc : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [Fintype I] (B : I → I → k) (T : I → I → I → k)
      (v : I → k) (z : I → Polynomial k),
      (∀ i, (z i).coeff 0 = 0 ∧ (z i).coeff 1 = v i) →
      (∀ i, ∑ j, (B i j + B j i) * v j = 0) →
      (∑ i, ∑ j, B i j * v i * v j) = 0 →
      let P := ∑ i, ∑ j, (Polynomial.C (B i j) * z i * z j +
        ∑ l, Polynomial.C (T i j l) * z i * z j * z l)
      P.coeff 2 = 0 ∧ P.coeff 3 = ∑ i, ∑ j, ∑ l, T i j l * v i * v j * v l) := by
  intro k I _ _ B T v z hz hr hi P
  have h₂ (i j : I) := Arc81.two (B i j) (z i) (z j) (hz i).1 (hz j).1
  have h₃ (i j l : I) := Arc81.three (T i j l) (z i) (z j) (z l) (hz i).1 (hz j).1 (hz l).1
  constructor
  · simpa only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_add,
      fun i j => (h₂ i j).1, fun i j l => (h₃ i j l).1, fun i => (hz i).2,
      Finset.sum_const_zero, add_zero] using hi
  · have hc := Arc81.cancel B v (fun i => (z i).coeff 2) hr
    simp only [Finset.sum_add_distrib] at hc
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_add, fun i j => (h₂ i j).2,
      fun i j l => (h₃ i j l).2, fun i => (hz i).2, Finset.sum_add_distrib, hc, zero_add]
