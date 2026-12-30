import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

theorem Conjectures.LanglandsBridges.DanusContactCompletedSquare : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 3] (I : Type) [Fintype I]
      (a b : I → k) (d : k),
      let V := (I → k) × (I → k) × k
      let Q := fun x : V => (∑ i, x.1 i * x.2.1 i) + x.2.2^2
      let l := fun x : V => (∑ i, (a i*x.1 i + b i*x.2.1 i)) + d*x.2.2
      ∃! t : V, (∀ x, Q (x+t) = Q x + l x + Q t) ∧
        Q t = (∑ i, a i*b i) + d^2 / 4) := by
  classical
  intro k _ _ I _ a b d V Q l
  have hn : (2:k) ≠ 0 := by
    simpa using (CharP.cast_eq_zero_iff k 3 2).not.mpr (by decide)
  have polar (x y : V) : Q (x+y) = Q x +
      ((∑ i, (y.2.1 i * x.1 i + y.1 i * x.2.1 i)) + 2*y.2.2*x.2.2) + Q y := by
    change (∑ i, (x.1 i + y.1 i) * (x.2.1 i + y.2.1 i)) + (x.2.2 + y.2.2)^2 = _
    simp only [Q,add_mul,mul_add,Finset.sum_add_distrib]
    simp_rw [show ∀ i, x.1 i * y.2.1 i = y.2.1 i * x.1 i from fun i => mul_comm _ _]
    ring
  refine ⟨(b,a,d/2),⟨?_,?_⟩,?_⟩
  · intro x
    rw [polar]
    have h : 2 * (d/2) = d := by field_simp
    simp only [l,h]
  · simp only [Q,div_pow,show (2:k)^2 = 4 by ring]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rintro ⟨u,v,c⟩ ⟨h,_⟩
  have eq (x : V) := add_left_cancel (add_right_cancel ((polar x (u,v,c)).symm.trans (h x)))
  have hu : u = b := by
    funext i
    simpa [l] using eq (0,(fun j => if j = i then 1 else 0),0)
  have hv : v = a := by
    funext i
    simpa [l] using eq ((fun j => if j = i then 1 else 0),0,0)
  have hc : 2*c = d := by simpa [l] using eq (0,0,1)
  exact Prod.ext hu (Prod.ext hv ((eq_div_iff hn).mpr ((mul_comm _ _).trans hc)))
