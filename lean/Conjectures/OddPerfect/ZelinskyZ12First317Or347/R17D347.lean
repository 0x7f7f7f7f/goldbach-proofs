import Conjectures.OddPerfect.ZelinskyZ12First317Or347.R17D347Check0
import Conjectures.OddPerfect.ZelinskyZ12First317Or347.R17D347Check1
import Conjectures.OddPerfect.ZelinskyZ12First317Or347.R17D347Check2
import Conjectures.OddPerfect.ZelinskyZ12First317Or347.R17D347Check3
import Conjectures.OddPerfect.ZelinskyZ12First317Or347.R17D347Check4
import Conjectures.OddPerfect.ZelinskyZ12First317Or347.R17D347Check5
import Conjectures.OddPerfect.ZelinskyZ12First317Or347.R17D347Check6

namespace Conjectures.OddPerfect.ZelinskyZ12First317Or347
open Conjectures.OddPerfect.ZelinskyZ12First313

namespace Z12Row17D347
open Z12Bands

set_option maxHeartbeats 3500000 in
private theorem checked347 : Z12Pair.cert 17 347 = true := by decide +kernel

theorem cleared : Clear 88485 88576 973 3293 0 0 :=
  (Clear.join_x (Clear.join_x (Clear.join_x (Clear.join_x (Clear.join_x (Clear.join_y (Clear.join_y (Clear.join_y (Clear.join_y (Clear.join_y band0s0 (Clear.join_y band0s1 band0s2)) (Clear.join_y band0s3 (Clear.join_y band0s4 band0s5))) (Clear.join_y (Clear.join_y band0s6 (Clear.join_y band0s7 band0s8)) (Clear.join_y (Clear.join_y band0s9 band0s10) (Clear.join_y band0s11 band0s12)))) (Clear.join_y (Clear.join_y (Clear.join_y band0s13 (Clear.join_y band0s14 band0s15)) (Clear.join_y (Clear.join_y band0s16 band0s17) (Clear.join_y band0s18 band0s19))) (Clear.join_y (Clear.join_y band0s20 (Clear.join_y band0s21 band0s22)) (Clear.join_y (Clear.join_y band0s23 band0s24) (Clear.join_y band0s25 band0s26))))) (Clear.join_y (Clear.join_y (Clear.join_y (Clear.join_y band0s27 (Clear.join_y band0s28 band0s29)) (Clear.join_y band0s30 (Clear.join_y band0s31 band0s32))) (Clear.join_y (Clear.join_y band0s33 (Clear.join_y band0s34 band0s35)) (Clear.join_y (Clear.join_y band0s36 band0s37) (Clear.join_y band0s38 band0s39)))) (Clear.join_y (Clear.join_y (Clear.join_y band0s40 (Clear.join_y band0s41 band0s42)) (Clear.join_y (Clear.join_y band0s43 band0s44) (Clear.join_y band0s45 band0s46))) (Clear.join_y (Clear.join_y band0s47 (Clear.join_y band0s48 band0s49)) (Clear.join_y (Clear.join_y band0s50 band0s51) (Clear.join_y band0s52 band0s53)))))) (Clear.join_y (Clear.join_y (Clear.join_y band1s0 (Clear.join_y band1s1 band1s2)) (Clear.join_y band1s3 (Clear.join_y band1s4 band1s5))) (Clear.join_y (Clear.join_y band1s6 (Clear.join_y band1s7 band1s8)) (Clear.join_y (Clear.join_y band1s9 band1s10) (Clear.join_y band1s11 band1s12))))) (Clear.join_x (Clear.join_y (Clear.join_y band2s0 band2s1) (Clear.join_y band2s2 (Clear.join_y band2s3 band2s4))) (Clear.join_y band3s0 (Clear.join_y band3s1 band3s2)))) (Clear.join_x (Clear.join_x (Clear.join_y band4s0 band4s1) (Clear.join_y band5s0 band5s1)) (Clear.join_x (Clear.join_y band6s0 band6s1) (Clear.join_y band7s0 band7s1)))) (Clear.join_x (Clear.join_x (Clear.join_x band8s0 band9s0) (Clear.join_x band10s0 band11s0)) (Clear.join_x (Clear.join_x band12s0 band13s0) (Clear.join_x band14s0 (Clear.join_x band15s0 (Clear.join_y band16s0 band16s1)))))) (Clear.join_x (Clear.join_x (Clear.join_x (Clear.join_x band17s0 band18s0) (Clear.join_x band19s0 band20s0)) (Clear.join_x (Clear.join_x band21s0 band22s0) (Clear.join_x band23s0 (Clear.join_x band24s0 band25s0)))) (Clear.join_x (Clear.join_x (Clear.join_x band26s0 band27s0) (Clear.join_x band28s0 band29s0)) (Clear.join_x (Clear.join_x band30s0 band31s0) (Clear.join_x band32s0 (Clear.join_x band33s0 band34s0))))))

/-- Every increasing completion at the initial segment (3,5,17,347) is impossible. -/
theorem excludeTail {x y u v : ℕ}
    (hdx : 347 < x) (hxy : x < y) (hyu : y < u) (huv : u < v)
    (hp : ∀ p ∈ [x,y,u,v], Nat.Prime p)
    (he : 3*5*17*347*x*y*u*v =
      2*(3-1)*(5-1)*(17-1)*(347-1)*(x-1)*(y-1)*(u-1)*(v-1)+3) : False := by
  have hcap := fifth_le (c:=17) (d:=347) checked347 hxy hyu huv hp he
  change x ≤ 3293 at hcap
  have hx : 973 < x := by
    have hlow : 88576 < (88576-88485)*x := by
      have hmin : ∀ q ∈ [y,u,v], x < q := by
        intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        omega
      refine Zed08.lowerNext (x:=x) (P:=88485) (T:=88576) (qs:=[y,u,v])
        (by decide) (by decide) (by decide) ((hp x (by simp)).odd_of_ne_two (by omega))
        (by omega) hmin (by simp) ?_
      simp only [List.prod_cons,List.prod_nil,Zed08.mProd_cons,mul_one,
        show Zed08.mProd [] = 1 by rfl,← mul_assoc]
      change 88485*x*y*u*v = 88576*(x-1)*(y-1)*(u-1)*(v-1)+3 at he
      omega
    omega
  exact cleared.elim hx hcap (by omega) hxy hyu huv hp he

/-- The equivalent ordered-tail formulation used by the support search. -/
theorem noTail {x y u v : ℕ} (h : Z12Pair.Tail 88485 88576 347 4 [x,y,u,v]) : False := by
  have hxy : x < y ∧ y < u ∧ u < v := by
    have h' := h.1
    simp [List.pairwise_cons] at h'
    omega
  apply Z12Row17D347.excludeTail (h.2.1 x List.mem_cons_self).2.2 hxy.1 hxy.2.1 hxy.2.2
    (fun p hp => (h.2.1 p hp).1)
  have he := h.2.2.2
  simp only [List.prod_cons,List.prod_nil,Zed08.mProd_cons,mul_one,
    show Zed08.mProd [] = 1 by rfl,← mul_assoc] at he
  exact he

end Z12Row17D347

open Z12Branch

theorem solved347 : Solved 17 347 := by
  apply of_noTail (by decide) (by decide)
  intro n x y u v _ _ _ _ _ _ _ _ ht
  exact Z12Row17D347.noTail ht

end Conjectures.OddPerfect.ZelinskyZ12First317Or347
