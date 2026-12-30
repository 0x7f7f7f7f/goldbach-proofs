import Conjectures.OddPerfect.ZelinskyZ12Tail263Part12984Part13934.Pieces0
import Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374.Rows

namespace Conjectures.OddPerfect.ZelinskyZ12Tail263Part12984Part13934

open Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374.Z11Compact
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem covered : Xs 67065 67072 12984 13934 :=
  (Xs.join (Xs.join (Xs.join (Xs.join (Xs.join (Xs.join step13003
 step13007)
 (Xs.join step13009
 step13033))
 (Xs.join (Xs.join step13037
 step13043)
 (Xs.join step13049
 step13063)))
 (Xs.join (Xs.join (Xs.join step13093
 step13099)
 (Xs.join step13103
 step13109))
 (Xs.join (Xs.join step13127
 step13147)
 (Xs.join step13163
 (Xs.join step13177
 step13183)))))
 (Xs.join (Xs.join (Xs.join (Xs.join step13187
 step13217)
 (Xs.join step13219
 step13229))
 (Xs.join (Xs.join step13249
 step13259)
 (Xs.join step13267
 (Xs.join step13297
 step13309))))
 (Xs.join (Xs.join (Xs.join step13313
 step13327)
 (Xs.join step13337
 step13339))
 (Xs.join (Xs.join step13367
 step13399)
 (Xs.join step13417
 (Xs.join step13457
 step13463))))))
 (Xs.join (Xs.join (Xs.join (Xs.join (Xs.join step13469
 step13477)
 (Xs.join step13487
 step13513))
 (Xs.join (Xs.join step13523
 step13537)
 (Xs.join step13553
 step13577)))
 (Xs.join (Xs.join (Xs.join step13597
 step13613)
 (Xs.join step13619
 step13627))
 (Xs.join (Xs.join step13633
 step13649)
 (Xs.join step13679
 (Xs.join step13687
 step13693)))))
 (Xs.join (Xs.join (Xs.join (Xs.join step13697
 step13709)
 (Xs.join step13723
 step13729))
 (Xs.join (Xs.join step13757
 step13759)
 (Xs.join step13763
 (Xs.join step13789
 step13799))))
 (Xs.join (Xs.join (Xs.join step13807
 step13829)
 (Xs.join step13859
 step13877))
 (Xs.join (Xs.join step13879
 step13883)
 (Xs.join step13903
 (Xs.join step13913
 step13933)))))))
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

end Conjectures.OddPerfect.ZelinskyZ12Tail263Part12984Part13934
