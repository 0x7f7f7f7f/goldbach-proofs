import Conjectures.OddPerfect.ZelinskyZ12Tail263Part11718Part12270.Pieces0
import Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374.Rows

namespace Conjectures.OddPerfect.ZelinskyZ12Tail263Part11718Part12270

open Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374.Z11Compact
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem covered : Xs 67065 67072 11718 12270 :=
  (Xs.join (Xs.join (Xs.join (Xs.join (Xs.join step11719
 step11743)
 (Xs.join step11777
 (Xs.join step11779
 step11783)))
 (Xs.join (Xs.join step11789
 step11807)
 (Xs.join step11813
 (Xs.join step11827
 step11839))))
 (Xs.join (Xs.join (Xs.join step11863
 step11887)
 (Xs.join step11897
 (Xs.join step11903
 step11909)))
 (Xs.join (Xs.join step11923
 (Xs.join step11927
 step11933))
 (Xs.join step11939
 (Xs.join step11953
 step11959)))))
 (Xs.join (Xs.join (Xs.join (Xs.join step11987
 step12007)
 (Xs.join step12043
 (Xs.join step12049
 step12073)))
 (Xs.join (Xs.join step12097
 step12107)
 (Xs.join step12109
 (Xs.join step12113
 step12119))))
 (Xs.join (Xs.join (Xs.join step12143
 step12149)
 (Xs.join step12157
 (Xs.join step12163
 step12197)))
 (Xs.join (Xs.join step12203
 (Xs.join step12227
 step12239))
 (Xs.join step12253
 (Xs.join step12263
 step12269))))))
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

end Conjectures.OddPerfect.ZelinskyZ12Tail263Part11718Part12270
