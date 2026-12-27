import Conjectures.OddPerfect.ZelinskyZ12First373Or383Or389.R17D389Check0
import Conjectures.OddPerfect.ZelinskyZ12First373Or383Or389.R17D389Check1
import Conjectures.OddPerfect.ZelinskyZ12First373Or383Or389.R17D389Check2

namespace Conjectures.OddPerfect.ZelinskyZ12First373Or383Or389
open Conjectures.OddPerfect.ZelinskyZ12First313

namespace Z12Row17D389
open Z12Bands

set_option maxHeartbeats 3500000 in
private theorem checked389 : Z12Pair.cert 17 389 = true := by decide +kernel

theorem cleared : Clear 99195 99328 746 2387 0 0 :=
  (Clear.join_x (Clear.join_x (Clear.join_x (Clear.join_x (Clear.join_y (Clear.join_y band0s0 (Clear.join_y band0s1 band0s2)) (Clear.join_y (Clear.join_y band0s3 band0s4) (Clear.join_y band0s5 band0s6))) (Clear.join_x (Clear.join_y band1s0 (Clear.join_y band1s1 band1s2)) (Clear.join_y band2s0 band2s1))) (Clear.join_x (Clear.join_y band3s0 band3s1) (Clear.join_x band4s0 band5s0))) (Clear.join_x (Clear.join_x band6s0 (Clear.join_x band7s0 band8s0)) (Clear.join_x (Clear.join_x band9s0 band10s0) (Clear.join_x band11s0 band12s0)))) (Clear.join_x (Clear.join_x (Clear.join_x (Clear.join_y band13s0 band13s1) (Clear.join_x band14s0 band15s0)) (Clear.join_x band16s0 (Clear.join_x band17s0 band18s0))) (Clear.join_x (Clear.join_x band19s0 (Clear.join_x band20s0 band21s0)) (Clear.join_x (Clear.join_x band22s0 band23s0) (Clear.join_x band24s0 band25s0)))))

/-- Every increasing completion at the initial segment (3,5,17,389) is impossible. -/
theorem excludeTail {x y u v : ℕ}
    (hdx : 389 < x) (hxy : x < y) (hyu : y < u) (huv : u < v)
    (hp : ∀ p ∈ [x,y,u,v], Nat.Prime p)
    (he : 3*5*17*389*x*y*u*v =
      2*(3-1)*(5-1)*(17-1)*(389-1)*(x-1)*(y-1)*(u-1)*(v-1)+3) : False := by
  have hcap := fifth_le (c:=17) (d:=389) checked389 hxy hyu huv hp he
  change x ≤ 2387 at hcap
  have hx : 746 < x := by
    have hlow : 99328 < (99328-99195)*x := by
      have hmin : ∀ q ∈ [y,u,v], x < q := by
        intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        omega
      refine Zed08.lowerNext (x:=x) (P:=99195) (T:=99328) (qs:=[y,u,v])
        (by decide) (by decide) (by decide) ((hp x (by simp)).odd_of_ne_two (by omega))
        (by omega) hmin (by simp) ?_
      simp only [List.prod_cons,List.prod_nil,Zed08.mProd_cons,mul_one,
        show Zed08.mProd [] = 1 by rfl,← mul_assoc]
      change 99195*x*y*u*v = 99328*(x-1)*(y-1)*(u-1)*(v-1)+3 at he
      omega
    omega
  exact cleared.elim hx hcap (by omega) hxy hyu huv hp he

/-- The equivalent ordered-tail formulation used by the support search. -/
theorem noTail {x y u v : ℕ} (h : Z12Pair.Tail 99195 99328 389 4 [x,y,u,v]) : False := by
  have hxy : x < y ∧ y < u ∧ u < v := by
    have h' := h.1
    simp [List.pairwise_cons] at h'
    omega
  apply Z12Row17D389.excludeTail (h.2.1 x List.mem_cons_self).2.2 hxy.1 hxy.2.1 hxy.2.2
    (fun p hp => (h.2.1 p hp).1)
  have he := h.2.2.2
  simp only [List.prod_cons,List.prod_nil,Zed08.mProd_cons,mul_one,
    show Zed08.mProd [] = 1 by rfl,← mul_assoc] at he
  exact he

end Z12Row17D389

open Z12Branch

theorem solved389 : Solved 17 389 := by
  apply of_noTail (by decide) (by decide)
  intro n x y u v _ _ _ _ _ _ _ _ ht
  exact Z12Row17D389.noTail ht

end Conjectures.OddPerfect.ZelinskyZ12First373Or383Or389
