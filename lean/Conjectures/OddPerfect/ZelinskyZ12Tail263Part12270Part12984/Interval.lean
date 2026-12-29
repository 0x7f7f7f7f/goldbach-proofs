import Conjectures.OddPerfect.ZelinskyZ12Tail263Part12270Part12984.Pieces0
import Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374.Rows

namespace Conjectures.OddPerfect.ZelinskyZ12Tail263Part12270Part12984

open Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374.Z11Compact
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem covered : Xs 67065 67072 12270 12984 :=
  (Xs.join (Xs.join (Xs.join (Xs.join (Xs.join step12277
 (Xs.join step12289
 step12323))
 (Xs.join step12329
 (Xs.join step12347
 step12373)))
 (Xs.join (Xs.join step12379
 (Xs.join step12409
 step12413))
 (Xs.join (Xs.join step12433
 step12437)
 (Xs.join step12457
 step12473))))
 (Xs.join (Xs.join (Xs.join step12487
 (Xs.join step12497
 step12503))
 (Xs.join (Xs.join step12517
 step12527)
 (Xs.join step12539
 step12553)))
 (Xs.join (Xs.join step12569
 (Xs.join step12577
 step12583))
 (Xs.join (Xs.join step12589
 step12613)
 (Xs.join step12619
 step12637)))))
 (Xs.join (Xs.join (Xs.join (Xs.join step12647
 (Xs.join step12653
 step12659))
 (Xs.join (Xs.join step12689
 step12697)
 (Xs.join step12703
 step12713)))
 (Xs.join (Xs.join step12739
 (Xs.join step12743
 step12757))
 (Xs.join (Xs.join step12763
 step12799)
 (Xs.join step12809
 step12823))))
 (Xs.join (Xs.join (Xs.join step12829
 (Xs.join step12889
 step12893))
 (Xs.join (Xs.join step12899
 step12907)
 (Xs.join step12917
 step12919)))
 (Xs.join (Xs.join step12923
 (Xs.join step12953
 step12959))
 (Xs.join (Xs.join step12967
 step12973)
 (Xs.join step12979
 step12983))))))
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

end Conjectures.OddPerfect.ZelinskyZ12Tail263Part12270Part12984
