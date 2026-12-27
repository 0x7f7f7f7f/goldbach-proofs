import Conjectures.OddPerfect.ZelinskyZ12First373Or383Or389.R17D373Check0
import Conjectures.OddPerfect.ZelinskyZ12First373Or383Or389.R17D373Check1
import Conjectures.OddPerfect.ZelinskyZ12First373Or383Or389.R17D373Check2
import Conjectures.OddPerfect.ZelinskyZ12First373Or383Or389.R17D373Check3

namespace Conjectures.OddPerfect.ZelinskyZ12First373Or383Or389
open Conjectures.OddPerfect.ZelinskyZ12First313

namespace Z12Row17D373
open Z12Bands

set_option maxHeartbeats 3500000 in
private theorem checked373 : Z12Pair.cert 17 373 = true := by decide +kernel

theorem cleared : Clear 95115 95232 813 2655 0 0 :=
  (Clear.join_x (Clear.join_x (Clear.join_x (Clear.join_x (Clear.join_y (Clear.join_y (Clear.join_y band0s0 band0s1) (Clear.join_y band0s2 (Clear.join_y band0s3 band0s4))) (Clear.join_y (Clear.join_y band0s5 band0s6) (Clear.join_y band0s7 (Clear.join_y band0s8 band0s9)))) (Clear.join_x (Clear.join_y (Clear.join_y band1s0 (Clear.join_y band1s1 band1s2)) (Clear.join_y band1s3 (Clear.join_y band1s4 band1s5))) (Clear.join_y (Clear.join_y band2s0 band2s1) (Clear.join_y band2s2 (Clear.join_y band2s3 band2s4))))) (Clear.join_x (Clear.join_x (Clear.join_y band3s0 (Clear.join_y band3s1 band3s2)) (Clear.join_y band4s0 band4s1)) (Clear.join_x (Clear.join_y band5s0 band5s1) (Clear.join_y band6s0 band6s1)))) (Clear.join_x (Clear.join_x band7s0 (Clear.join_x band8s0 band9s0)) (Clear.join_x (Clear.join_x band10s0 band11s0) (Clear.join_x band12s0 band13s0)))) (Clear.join_x (Clear.join_x (Clear.join_x band14s0 (Clear.join_x (Clear.join_y band15s0 band15s1) (Clear.join_y band16s0 band16s1))) (Clear.join_x (Clear.join_x band17s0 (Clear.join_y band18s0 band18s1)) (Clear.join_x band19s0 band20s0))) (Clear.join_x (Clear.join_x (Clear.join_x band21s0 band22s0) (Clear.join_x band23s0 band24s0)) (Clear.join_x (Clear.join_x band25s0 band26s0) (Clear.join_x band27s0 band28s0)))))

/-- Every increasing completion at the initial segment (3,5,17,373) is impossible. -/
theorem excludeTail {x y u v : ℕ}
    (hdx : 373 < x) (hxy : x < y) (hyu : y < u) (huv : u < v)
    (hp : ∀ p ∈ [x,y,u,v], Nat.Prime p)
    (he : 3*5*17*373*x*y*u*v =
      2*(3-1)*(5-1)*(17-1)*(373-1)*(x-1)*(y-1)*(u-1)*(v-1)+3) : False := by
  have hcap := fifth_le (c:=17) (d:=373) checked373 hxy hyu huv hp he
  change x ≤ 2655 at hcap
  have hx : 813 < x := by
    have hlow : 95232 < (95232-95115)*x := by
      have hmin : ∀ q ∈ [y,u,v], x < q := by
        intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        omega
      refine Zed08.lowerNext (x:=x) (P:=95115) (T:=95232) (qs:=[y,u,v])
        (by decide) (by decide) (by decide) ((hp x (by simp)).odd_of_ne_two (by omega))
        (by omega) hmin (by simp) ?_
      simp only [List.prod_cons,List.prod_nil,Zed08.mProd_cons,mul_one,
        show Zed08.mProd [] = 1 by rfl,← mul_assoc]
      change 95115*x*y*u*v = 95232*(x-1)*(y-1)*(u-1)*(v-1)+3 at he
      omega
    omega
  exact cleared.elim hx hcap (by omega) hxy hyu huv hp he

/-- The equivalent ordered-tail formulation used by the support search. -/
theorem noTail {x y u v : ℕ} (h : Z12Pair.Tail 95115 95232 373 4 [x,y,u,v]) : False := by
  have hxy : x < y ∧ y < u ∧ u < v := by
    have h' := h.1
    simp [List.pairwise_cons] at h'
    omega
  apply Z12Row17D373.excludeTail (h.2.1 x List.mem_cons_self).2.2 hxy.1 hxy.2.1 hxy.2.2
    (fun p hp => (h.2.1 p hp).1)
  have he := h.2.2.2
  simp only [List.prod_cons,List.prod_nil,Zed08.mProd_cons,mul_one,
    show Zed08.mProd [] = 1 by rfl,← mul_assoc] at he
  exact he

end Z12Row17D373

open Z12Branch

theorem solved373 : Solved 17 373 := by
  apply of_noTail (by decide) (by decide)
  intro n x y u v _ _ _ _ _ _ _ _ ht
  exact Z12Row17D373.noTail ht

end Conjectures.OddPerfect.ZelinskyZ12First373Or383Or389
