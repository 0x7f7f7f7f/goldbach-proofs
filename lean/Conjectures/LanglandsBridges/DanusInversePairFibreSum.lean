import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Ring.Units

section

end

section
namespace Pair85

theorem fiber {K k : Type} [Field K] [Fintype K] [Field k] (m : K) (r : Kˣ) (a : k) :
    (by classical exact
      (∑ y : Kˣ, if r.val * y.val + y.val = m then a else 0) =
        if m = 0 then (if r = -1 then (Fintype.card Kˣ : k) * a else 0)
        else (if r = -1 then 0 else a)) := by
  classical
  by_cases hr : r = -1
  · subst r
    by_cases hm : m = 0
    · simp [hm, nsmul_eq_mul]
    · simp [hm, Ne.symm hm]
  have hd : r.val + 1 ≠ 0 := fun h => hr (Units.ext (add_eq_zero_iff_eq_neg.mp h))
  have he (y : Kˣ) : r.val * y.val + y.val = m ↔ y.val = m / (r.val + 1) := by
    rw [eq_div_iff hd, mul_comm y.val, add_mul, one_mul]
  by_cases hm : m = 0
  · subst m
    simp [he, hr]
  let y₀ : Kˣ := Units.mk0 (m / (r.val + 1)) (div_ne_zero hm hd)
  have hu (y : Kˣ) : r.val * y.val + y.val = m ↔ y = y₀ :=
    (he y).trans ⟨fun h => Units.ext h, fun h => congrArg Units.val h⟩
  simp [hm, hr, hu]

end Pair85
end

section
namespace Pair85

theorem omitOne {K k : Type} [Field K] [Fintype K] [Field k] (χ : Kˣ →* kˣ)
    (hχ : ∃ x, χ x ≠ 1) : (by
      classical
      exact (∑ r : Kˣ, if r = -1 then (0 : k) else (χ r).val) = -(χ (-1)).val) := by
  classical
  obtain ⟨x, hx⟩ := hχ
  have hx' : (χ x).val ≠ 1 := fun e => hx (Units.ext e)
  have hs : (∑ r : Kˣ, (χ r).val) = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hx')
    rw [sub_mul, one_mul, sub_eq_zero, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun r => ?_
    simp only [Equiv.coe_mulLeft, map_mul, Units.val_mul]
  apply eq_neg_of_add_eq_zero_left
  calc
    _ = ∑ r : Kˣ, ((if r = -1 then (0 : k) else (χ r).val) +
        (if r = -1 then (χ r).val else 0)) := by
      rw [Finset.sum_add_distrib]
      simp
    _ = ∑ r : Kˣ, (χ r).val := by
      refine Finset.sum_congr rfl fun r _ => ?_
      split <;> simp
    _ = 0 := hs

end Pair85
end

theorem Conjectures.LanglandsBridges.DanusInversePairFibreSum : (by
  classical
  exact
    ∀ (K k : Type) [Field K] [Fintype K] [Field k] [CharZero k]
      (χ : Kˣ →* kˣ), (∃ x, χ x ≠ 1) →
      ∀ m : K,
        (∑ p : Kˣ × Kˣ, if p.1.val+p.2.val = m then (χ (p.1/p.2)).val else 0) =
        if m = 0 then (Fintype.card Kˣ : k) * (χ (-1)).val else -(χ (-1)).val) := by
  classical
  intro K k _ _ _ _ χ hχ m
  let e : Kˣ × Kˣ ≃ Kˣ × Kˣ :=
    { toFun := fun p => (p.1 * p.2, p.2)
      invFun := fun p => (p.1 / p.2, p.2)
      left_inv := fun p => Prod.ext (mul_div_cancel_right _ _) rfl
      right_inv := fun p => Prod.ext (div_mul_cancel _ _) rfl }
  let f (p : Kˣ × Kˣ) := if p.1.val + p.2.val = m then (χ (p.1 / p.2)).val else 0
  refine (Equiv.sum_comp e f).symm.trans ?_
  rw [Fintype.sum_prod_type]
  simp only [e, f, Equiv.coe_fn_mk, Units.val_mul, mul_div_cancel_right]
  by_cases hm : m = 0
  · simp [Pair85.fiber, hm]
  · simp only [Pair85.fiber, hm, ite_false]
    exact Pair85.omitOne χ hχ
