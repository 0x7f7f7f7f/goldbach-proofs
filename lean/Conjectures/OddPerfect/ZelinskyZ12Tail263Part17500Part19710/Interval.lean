import Conjectures.OddPerfect.ZelinskyZ12Tail263Part17500Part19710.Pieces0
import Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374.Rows

namespace Conjectures.OddPerfect.ZelinskyZ12Tail263Part17500Part19710

open Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374.Z11Compact
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem covered : Xs 67065 67072 17500 19710 :=
  (Xs.join (Xs.join (Xs.join (Xs.join (Xs.join (Xs.join (Xs.join step17509
 step17519)
 (Xs.join step17539
 step17569))
 (Xs.join (Xs.join step17573
 step17597)
 (Xs.join step17599
 (Xs.join step17609
 step17623))))
 (Xs.join (Xs.join (Xs.join step17627
 step17657)
 (Xs.join step17659
 step17669))
 (Xs.join (Xs.join step17683
 step17707)
 (Xs.join step17713
 (Xs.join step17729
 step17737)))))
 (Xs.join (Xs.join (Xs.join (Xs.join step17747
 step17789)
 (Xs.join step17807
 step17827))
 (Xs.join (Xs.join step17837
 step17839)
 (Xs.join step17863
 (Xs.join step17903
 step17909))))
 (Xs.join (Xs.join (Xs.join step17923
 step17929)
 (Xs.join step17939
 (Xs.join step17957
 step17959)))
 (Xs.join (Xs.join step17977
 step17989)
 (Xs.join step18013
 (Xs.join step18043
 step18047))))))
 (Xs.join (Xs.join (Xs.join (Xs.join (Xs.join step18049
 step18059)
 (Xs.join step18077
 step18097))
 (Xs.join (Xs.join step18119
 step18127)
 (Xs.join step18133
 (Xs.join step18143
 step18149))))
 (Xs.join (Xs.join (Xs.join step18169
 step18199)
 (Xs.join step18217
 (Xs.join step18223
 step18229)))
 (Xs.join (Xs.join step18233
 step18253)
 (Xs.join step18257
 (Xs.join step18269
 step18287)))))
 (Xs.join (Xs.join (Xs.join (Xs.join step18289
 step18307)
 (Xs.join step18313
 step18329))
 (Xs.join (Xs.join step18353
 step18367)
 (Xs.join step18379
 (Xs.join step18397
 step18413))))
 (Xs.join (Xs.join (Xs.join step18427
 step18433)
 (Xs.join step18439
 (Xs.join step18443
 step18457)))
 (Xs.join (Xs.join step18493
 step18503)
 (Xs.join step18517
 (Xs.join step18523
 step18539)))))))
 (Xs.join (Xs.join (Xs.join (Xs.join (Xs.join (Xs.join step18553
 step18583)
 (Xs.join step18587
 step18593))
 (Xs.join (Xs.join step18617
 step18637)
 (Xs.join step18679
 (Xs.join step18713
 step18719))))
 (Xs.join (Xs.join (Xs.join step18743
 step18749)
 (Xs.join step18757
 step18773))
 (Xs.join (Xs.join step18787
 step18793)
 (Xs.join step18797
 (Xs.join step18839
 step18859)))))
 (Xs.join (Xs.join (Xs.join (Xs.join step18869
 step18899)
 (Xs.join step18913
 step18917))
 (Xs.join (Xs.join step18919
 step18947)
 (Xs.join step18959
 (Xs.join step18979
 step19009))))
 (Xs.join (Xs.join (Xs.join step19013
 step19037)
 (Xs.join step19069
 (Xs.join step19073
 step19079)))
 (Xs.join (Xs.join step19087
 step19139)
 (Xs.join step19157
 (Xs.join step19163
 step19183))))))
 (Xs.join (Xs.join (Xs.join (Xs.join (Xs.join step19207
 step19213)
 (Xs.join step19219
 step19237))
 (Xs.join (Xs.join step19249
 step19259)
 (Xs.join step19267
 (Xs.join step19273
 step19289))))
 (Xs.join (Xs.join (Xs.join step19309
 step19319)
 (Xs.join step19333
 (Xs.join step19373
 step19379)))
 (Xs.join (Xs.join step19387
 step19403)
 (Xs.join step19417
 (Xs.join step19423
 step19427)))))
 (Xs.join (Xs.join (Xs.join (Xs.join step19429
 step19433)
 (Xs.join step19447
 step19457))
 (Xs.join (Xs.join step19469
 step19477)
 (Xs.join step19489
 (Xs.join step19507
 step19543))))
 (Xs.join (Xs.join (Xs.join step19553
 step19559)
 (Xs.join step19577
 (Xs.join step19583
 step19597)))
 (Xs.join (Xs.join step19603
 step19609)
 (Xs.join step19697
 (Xs.join step19699
 step19709))))))))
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

end Conjectures.OddPerfect.ZelinskyZ12Tail263Part17500Part19710
