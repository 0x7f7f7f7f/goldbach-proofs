import Conjectures.OddPerfect.ZelinskyZ12Tail263Part13934Part15188.Pieces0
import Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374.Rows

namespace Conjectures.OddPerfect.ZelinskyZ12Tail263Part13934Part15188

open Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374.Z11Compact
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem covered : Xs 67065 67072 13934 15188 :=
  (Xs.join (Xs.join (Xs.join (Xs.join (Xs.join (Xs.join step13963
 step13967)
 (Xs.join step13997
 (Xs.join step13999
 step14029)))
 (Xs.join (Xs.join step14033
 (Xs.join step14057
 step14083))
 (Xs.join step14087
 (Xs.join step14107
 step14143))))
 (Xs.join (Xs.join (Xs.join step14149
 step14153)
 (Xs.join step14159
 (Xs.join step14173
 step14177)))
 (Xs.join (Xs.join step14197
 (Xs.join step14207
 step14243))
 (Xs.join step14249
 (Xs.join step14293
 step14303)))))
 (Xs.join (Xs.join (Xs.join (Xs.join step14323
 step14327)
 (Xs.join step14347
 (Xs.join step14369
 step14387)))
 (Xs.join (Xs.join step14389
 (Xs.join step14407
 step14419))
 (Xs.join step14423
 (Xs.join step14437
 step14447))))
 (Xs.join (Xs.join (Xs.join step14449
 (Xs.join step14479
 step14489))
 (Xs.join step14503
 (Xs.join step14533
 step14537)))
 (Xs.join (Xs.join step14543
 (Xs.join step14549
 step14557))
 (Xs.join step14563
 (Xs.join step14593
 step14627))))))
 (Xs.join (Xs.join (Xs.join (Xs.join (Xs.join step14629
 step14633)
 (Xs.join step14639
 (Xs.join step14653
 step14657)))
 (Xs.join (Xs.join step14669
 (Xs.join step14683
 step14699))
 (Xs.join step14713
 (Xs.join step14717
 step14737))))
 (Xs.join (Xs.join (Xs.join step14747
 step14753)
 (Xs.join step14759
 (Xs.join step14767
 step14779)))
 (Xs.join (Xs.join step14783
 (Xs.join step14797
 step14813))
 (Xs.join step14827
 (Xs.join step14843
 step14867)))))
 (Xs.join (Xs.join (Xs.join (Xs.join step14869
 step14879)
 (Xs.join step14887
 (Xs.join step14897
 step14923)))
 (Xs.join (Xs.join step14929
 (Xs.join step14939
 step14947))
 (Xs.join step14957
 (Xs.join step14969
 step14983))))
 (Xs.join (Xs.join (Xs.join step15013
 (Xs.join step15017
 step15053))
 (Xs.join step15073
 (Xs.join step15077
 step15083)))
 (Xs.join (Xs.join step15107
 (Xs.join step15137
 step15139))
 (Xs.join step15149
 (Xs.join step15173
 step15187)))))))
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

end Conjectures.OddPerfect.ZelinskyZ12Tail263Part13934Part15188
