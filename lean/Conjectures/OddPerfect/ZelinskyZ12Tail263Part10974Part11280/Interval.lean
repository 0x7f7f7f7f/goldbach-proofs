import Conjectures.OddPerfect.ZelinskyZ12Tail263Part10974Part11280.Pieces0
import Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374.Rows

namespace Conjectures.OddPerfect.ZelinskyZ12Tail263Part10974Part11280

open Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374.Z11Compact
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem covered : Xs 67065 67072 10974 11280 :=
  (Xs.join (Xs.join (Xs.join (Xs.join step10979
 (Xs.join step10987
 step10993))
 (Xs.join step11003
 (Xs.join step11027
 step11057)))
 (Xs.join (Xs.join step11059
 (Xs.join step11069
 step11083))
 (Xs.join step11087
 (Xs.join step11093
 step11113))))
 (Xs.join (Xs.join (Xs.join step11117
 (Xs.join step11149
 step11159))
 (Xs.join step11173
 (Xs.join step11177
 step11197)))
 (Xs.join (Xs.join step11213
 (Xs.join step11239
 step11243))
 (Xs.join step11257
 (Xs.join step11273
 step11279)))))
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

end Conjectures.OddPerfect.ZelinskyZ12Tail263Part10974Part11280
