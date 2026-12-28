import Mathlib

open scoped Classical
open Finset

namespace BX

private theorem walsh (S : Finset ℕ) (f : ℕ → ℕ) :
    (∑ T ∈ S.powerset, ∏ i ∈ T, (-1 : ℤ) ^ f i) =
      if ∀ i ∈ S, f i % 2 = 0 then (S.powerset.card : ℤ) else 0 := by
  rw [← prod_one_add]
  split
  · rename_i h
    calc
      _ = ∏ _i ∈ S, (2 : ℤ) := by
        refine prod_congr rfl fun i hi => ?_
        rw [neg_one_pow_eq_pow_mod_two, h i hi]
        norm_num
      _ = _ := by simp
  · rename_i h
    push Not at h
    obtain ⟨i, hi, hn⟩ := h
    refine prod_eq_zero hi ?_
    rw [neg_one_pow_eq_pow_mod_two, show f i % 2 = 1 by omega]
    norm_num

theorem count (R I : Finset ℕ) (A : ℕ → ℕ → ℕ)
    (z : ℕ → ℕ) (hk : ((R.powerset.filter fun U =>
      ∀ j ∈ I, (∑ q ∈ U, A q j) % 2 = 0) = {∅})) :
    (R.powerset.card) * ((I.powerset.filter fun X =>
        ∀ q ∈ R, (z q + ∑ j ∈ X, A q j) % 2 = 0).card) = I.powerset.card := by
  let W := fun (X U : Finset ℕ) => ∏ q ∈ U, (-1 : ℤ) ^ (z q + ∑ j ∈ X, A q j)
  have hrow (X : Finset ℕ) : (∑ U ∈ R.powerset, W X U) =
      if ∀ q ∈ R, (z q + ∑ j ∈ X, A q j) % 2 = 0 then (R.powerset.card : ℤ) else 0 :=
    walsh R (fun q => z q + ∑ j ∈ X, A q j)
  have hcol (U : Finset ℕ) : (∑ X ∈ I.powerset, W X U) =
      if ∀ j ∈ I, (∑ q ∈ U, A q j) % 2 = 0 then
        (-1 : ℤ) ^ (∑ q ∈ U, z q) * I.powerset.card else 0 := by
    calc
      _ = (-1 : ℤ) ^ (∑ q ∈ U, z q) *
          (∑ X ∈ I.powerset, ∏ j ∈ X, (-1 : ℤ) ^ (∑ q ∈ U, A q j)) := by
        rw [mul_sum]
        refine sum_congr rfl fun X _ => ?_
        unfold W
        rw [prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, sum_add_distrib,
          sum_comm (s := U) (t := X), pow_add]
      _ = _ := by
        rw [walsh I (fun j => ∑ q ∈ U, A q j), mul_ite, mul_zero]
  have h := sum_comm (s := I.powerset) (t := R.powerset) (f := W)
  simp_rw [hrow, hcol] at h
  rw [← sum_filter, ← sum_filter, hk, sum_singleton, sum_empty, pow_zero, one_mul,
    sum_const, nsmul_eq_mul, mul_comm] at h
  exact_mod_cast h

end BX
