import Mathlib
import Conjectures.OddPerfect.ZelinskyZ12Tail103Upper.R19D103C
import Conjectures.OddPerfect.ZelinskyZ12Tail103Upper.R19D103D

open Conjectures.OddPerfect.ZelinskyZ12First313 Conjectures.OddPerfect.ZelinskyZ12Tail103Upper
open Z12Bands Zed08

theorem Conjectures.OddPerfect.ZelinskyZ12Tail103Upper : (∀ x y u v : ℕ, 1439 < x → x ≤ 4196 → x < y → y < u → u < v →
 x.Prime → y.Prime → u.Prime → v.Prime →
 29355*x*y*u*v ≠ 29376*(x-1)*(y-1)*(u-1)*(v-1)+3) := by
  intro x y u v hx hx' hxy hyu huv px py pu pv he
  apply Clear.join_x Z12Row19D103C.cleared Z12Row19D103D.cleared x y u v hx hx'
    (by omega) (.inl rfl)
  refine ⟨?_,?_,rfl,?_⟩
  · simp [List.pairwise_cons]
    omega
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    have hpr : p.Prime := by rcases hp with rfl|rfl|rfl|rfl <;> assumption
    exact ⟨hpr,hpr.odd_of_ne_two (by omega),by omega⟩
  · simp only [List.prod_cons,List.prod_nil,mProd_cons,show mProd [] = 1 by rfl,
      mul_one,← mul_assoc]
    exact he
