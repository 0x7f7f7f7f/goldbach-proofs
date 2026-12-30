import Conjectures.OddPerfect.ZelinskyZ12Tail263Part15188Part16674.Pieces0
import Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374.Rows

namespace Conjectures.OddPerfect.ZelinskyZ12Tail263Part15188Part16674

open Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374.Z11Compact
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem covered : Xs 67065 67072 15188 16674 :=
  (Xs.join (Xs.join (Xs.join (Xs.join (Xs.join (Xs.join step15193
 (Xs.join step15217
 step15227))
 (Xs.join step15259
 (Xs.join step15263
 step15269)))
 (Xs.join (Xs.join step15277
 (Xs.join step15287
 step15289))
 (Xs.join (Xs.join step15299
 step15307)
 (Xs.join step15313
 step15319))))
 (Xs.join (Xs.join (Xs.join step15329
 (Xs.join step15349
 step15359))
 (Xs.join (Xs.join step15373
 step15377)
 (Xs.join step15383
 step15413)))
 (Xs.join (Xs.join step15427
 (Xs.join step15439
 step15443))
 (Xs.join (Xs.join step15467
 step15473)
 (Xs.join step15493
 step15497)))))
 (Xs.join (Xs.join (Xs.join (Xs.join step15527
 (Xs.join step15559
 step15569))
 (Xs.join (Xs.join step15583
 step15619)
 (Xs.join step15629
 step15643)))
 (Xs.join (Xs.join step15647
 (Xs.join step15649
 step15667))
 (Xs.join (Xs.join step15679
 step15683)
 (Xs.join step15727
 step15733))))
 (Xs.join (Xs.join (Xs.join step15737
 (Xs.join step15739
 step15749))
 (Xs.join (Xs.join step15767
 step15773)
 (Xs.join step15787
 step15797)))
 (Xs.join (Xs.join step15803
 (Xs.join step15809
 step15817))
 (Xs.join (Xs.join step15823
 step15859)
 (Xs.join step15877
 step15887))))))
 (Xs.join (Xs.join (Xs.join (Xs.join (Xs.join step15889
 (Xs.join step15907
 step15919))
 (Xs.join (Xs.join step15923
 step15937)
 (Xs.join step15959
 step15973)))
 (Xs.join (Xs.join step16007
 (Xs.join step16033
 step16057))
 (Xs.join (Xs.join step16063
 step16067)
 (Xs.join step16069
 step16073))))
 (Xs.join (Xs.join (Xs.join step16087
 (Xs.join step16097
 step16103))
 (Xs.join (Xs.join step16127
 step16139)
 (Xs.join step16183
 step16187)))
 (Xs.join (Xs.join step16189
 (Xs.join step16193
 step16217))
 (Xs.join (Xs.join step16223
 step16229)
 (Xs.join step16249
 step16267)))))
 (Xs.join (Xs.join (Xs.join (Xs.join step16273
 (Xs.join step16319
 step16333))
 (Xs.join (Xs.join step16339
 step16349)
 (Xs.join step16363
 step16369)))
 (Xs.join (Xs.join step16417
 (Xs.join step16427
 step16433))
 (Xs.join (Xs.join step16447
 step16453)
 (Xs.join step16477
 step16487))))
 (Xs.join (Xs.join (Xs.join step16493
 (Xs.join step16519
 step16529))
 (Xs.join (Xs.join step16547
 step16553)
 (Xs.join step16567
 step16573)))
 (Xs.join (Xs.join step16603
 (Xs.join step16607
 step16619))
 (Xs.join (Xs.join step16633
 step16649)
 (Xs.join step16657
 step16673)))))))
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

end Conjectures.OddPerfect.ZelinskyZ12Tail263Part15188Part16674
