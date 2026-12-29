import Conjectures.OddPerfect.ZelinskyZ12Tail263Part11280Part11718.Pieces0
import Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374.Rows

namespace Conjectures.OddPerfect.ZelinskyZ12Tail263Part11280Part11718

open Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374.Z11Compact
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem covered : Xs 67065 67072 11280 11718 :=
  (Xs.join (Xs.join (Xs.join (Xs.join step11287
 (Xs.join step11299
 step11317))
 (Xs.join (Xs.join step11329
 step11353)
 (Xs.join step11369
 step11383)))
 (Xs.join (Xs.join (Xs.join step11393
 step11399)
 (Xs.join step11423
 step11437))
 (Xs.join (Xs.join step11443
 step11447)
 (Xs.join step11467
 step11483))))
 (Xs.join (Xs.join (Xs.join (Xs.join step11489
 step11497)
 (Xs.join step11503
 step11519))
 (Xs.join (Xs.join step11549
 step11579)
 (Xs.join step11587
 step11593)))
 (Xs.join (Xs.join (Xs.join step11597
 step11617)
 (Xs.join step11633
 step11657))
 (Xs.join (Xs.join step11677
 step11689)
 (Xs.join step11699
 step11717)))))
open Zed08

theorem exclude {a b x y u v : ℕ} (s : Xs 67065 67072 a b)
    (hx : a ≤ x) (hx' : x < b) (hm : 263 < x)
    (hxy : x < y) (hyu : y < u) (huv : u < v)
    (px : x.Prime) (py : y.Prime) (pu : u.Prime) (pv : v.Prime) :
    67065*x*y*u*v ≠ 67072*(x-1)*(y-1)*(u-1)*(v-1)+3 := by
  intro he
  apply s.block (m:=263) x hx hx' [y,u,v] (by unfold Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374.Z11Compact.Field; decide)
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

end Conjectures.OddPerfect.ZelinskyZ12Tail263Part11280Part11718
