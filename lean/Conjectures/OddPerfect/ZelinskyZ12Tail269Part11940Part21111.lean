import Mathlib
import Conjectures.OddPerfect.ZelinskyZ12Tail269Part11940Part21111.Interval

open Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374.Z11Compact Zed08
theorem Conjectures.OddPerfect.ZelinskyZ12Tail269Part11940Part21111 : (∀ x y u v : ℕ, 11940 ≤ x → x < 21111 → x < y → y < u → u < v →
 x.Prime → y.Prime → u.Prime → v.Prime →
 68595*x*y*u*v ≠ 68608*(x-1)*(y-1)*(u-1)*(v-1)+3) := by
  intro x y u v hx hx' hxy hyu huv px py pu pv he
  have hm : 269 < x := by omega
  apply Conjectures.OddPerfect.ZelinskyZ12Tail269Part11940Part21111.checkedInterval.block (m:=269) x hx hx' [y,u,v] (by unfold Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374.Z11Compact.Field; decide)
  refine ⟨?_,?_,rfl,?_⟩
  · simp [List.pairwise_cons]
    omega
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    have hpr : i.Prime := by rcases hi with rfl|rfl|rfl|rfl <;> assumption
    exact ⟨hpr,hpr.odd_of_ne_two (by omega),by omega⟩
  · simp only [List.prod_cons,List.prod_nil,mProd_cons,show mProd [] = 1 by rfl,
      mul_one,← mul_assoc]
    exact he
