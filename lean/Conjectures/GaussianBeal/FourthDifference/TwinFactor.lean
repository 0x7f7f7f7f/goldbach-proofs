import Conjectures.GaussianBeal.FourthDifference.GBLineCore
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

namespace Twin
open GaussianBealOdd

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem coord_bound (a : G) (m : ℤ) (h : (N a : ℤ) ≤ m^2) (hm : 0 ≤ m) :
    (-m ≤ a.re ∧ a.re ≤ m) ∧ (-m ≤ a.im ∧ a.im ≤ m) := by
  rw [N_cast] at h
  constructor
  · exact abs_le.mp (le_trans (sq_le_sq.mp (show a.re ^ 2 ≤ m ^ 2 by
      linarith [sq_nonneg a.im])) (le_of_eq (abs_of_nonneg hm)))
  · exact abs_le.mp (le_trans (sq_le_sq.mp (show a.im ^ 2 ≤ m ^ 2 by
      linarith [sq_nonneg a.re])) (le_of_eq (abs_of_nonneg hm)))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem unit_four (a : G) (ha : N a = 1) : a^4 = 1 := by
  obtain ⟨⟨r,s⟩,⟨t,u⟩⟩ := coord_bound a 1 (by omega) (by decide)
  rcases a with ⟨a,b⟩
  change -1 ≤ a at r
  change a ≤ 1 at s
  change -1 ≤ b at t
  change b ≤ 1 at u
  revert ha
  interval_cases a <;> interval_cases b <;> decide

variable {a b c : G}

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem splitAway {r : ℕ} (hr : Odd r) (s : Solution a b c 5 5 r)
    (h : IsCoprime (a+b) (5:G)) : ∃ t : G, a+b=t^r := by
  let d := a+b
  let f := 5*b^4+d*(-10*b^3+10*b^2*d-5*b*d^2+d^3)
  have cp : IsCoprime d b := by simpa [d] using s.ab.add_mul_left_left 1
  have cf : IsCoprime d f := (h.mul_right cp.pow_right).add_mul_left_right _
  have eq : d*f=c^r := by unfold f d; linear_combination s.eqn
  obtain ⟨x,e,hx⟩ := exists_associated_pow_of_mul_eq_pow' cf eq
  have ue : N (e:G) = 1 := Zsqrtd.norm_eq_one_iff.mpr e.isUnit
  refine ⟨x*(e:G)^r,?_⟩
  have p : ((e:G)^r)^r = (e:G) := by
    obtain ⟨j,hj⟩ := hr
    rw [←pow_mul,hj,show (2*j+1)*(2*j+1)=4*(j*j+j)+1 by ring,
        pow_add,pow_mul,unit_four _ ue,one_pow,one_mul,pow_one]
  rw [mul_pow,p,hx]

end Twin
