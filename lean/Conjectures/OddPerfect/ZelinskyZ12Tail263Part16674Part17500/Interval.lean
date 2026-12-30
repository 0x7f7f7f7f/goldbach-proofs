import Conjectures.OddPerfect.ZelinskyZ12Tail263Part16674Part17500.Pieces0
import Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374.Rows

namespace Conjectures.OddPerfect.ZelinskyZ12Tail263Part16674Part17500

open Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374.Z11Compact
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem covered : Xs 67065 67072 16674 17500 :=
  (Xs.join (Xs.join (Xs.join (Xs.join (Xs.join step16693
 (Xs.join step16699
 step16703))
 (Xs.join (Xs.join step16747
 step16759)
 (Xs.join step16787
 step16823)))
 (Xs.join (Xs.join step16829
 (Xs.join step16843
 step16879))
 (Xs.join (Xs.join step16883
 step16889)
 (Xs.join step16903
 step16927))))
 (Xs.join (Xs.join (Xs.join step16937
 (Xs.join step16943
 step16963))
 (Xs.join (Xs.join step16979
 step16987)
 (Xs.join step16993
 step17027)))
 (Xs.join (Xs.join step17029
 (Xs.join step17033
 step17047))
 (Xs.join (Xs.join step17053
 step17077)
 (Xs.join step17093
 step17099)))))
 (Xs.join (Xs.join (Xs.join (Xs.join step17107
 (Xs.join step17117
 step17123))
 (Xs.join (Xs.join step17159
 step17167)
 (Xs.join step17183
 step17189)))
 (Xs.join (Xs.join step17203
 (Xs.join step17207
 step17209))
 (Xs.join (Xs.join step17257
 step17293)
 (Xs.join step17299
 step17317))))
 (Xs.join (Xs.join (Xs.join step17327
 (Xs.join step17333
 step17377))
 (Xs.join (Xs.join step17383
 step17387)
 (Xs.join step17389
 step17393)))
 (Xs.join (Xs.join (Xs.join step17417
 step17419)
 (Xs.join step17449
 step17467))
 (Xs.join (Xs.join step17483
 step17489)
 (Xs.join step17497
 lastGap))))))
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

end Conjectures.OddPerfect.ZelinskyZ12Tail263Part16674Part17500
