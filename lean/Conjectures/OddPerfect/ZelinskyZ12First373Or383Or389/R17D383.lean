import Conjectures.OddPerfect.ZelinskyZ12First373Or383Or389.R17D383Check0
import Conjectures.OddPerfect.ZelinskyZ12First373Or383Or389.R17D383Check1
import Conjectures.OddPerfect.ZelinskyZ12First373Or383Or389.R17D383Check2
import Conjectures.OddPerfect.ZelinskyZ12First373Or383Or389.R17D383Check3
import Conjectures.OddPerfect.ZelinskyZ12First373Or383Or389.R17D383Check4

namespace Conjectures.OddPerfect.ZelinskyZ12First373Or383Or389
open Conjectures.OddPerfect.ZelinskyZ12First313

namespace Z12Row17D383
open Z12Bands

set_option maxHeartbeats 3500000 in
private theorem checked383 : Z12Pair.cert 17 383 = true := by decide +kernel

theorem cleared : Clear 97665 97792 770 2480 0 0 :=
  (Clear.join_x (Clear.join_x (Clear.join_x (Clear.join_x (Clear.join_y (Clear.join_y (Clear.join_y (Clear.join_y (Clear.join_y band0s0 band0s1) (Clear.join_y band0s2 band0s3)) (Clear.join_y (Clear.join_y band0s4 band0s5) (Clear.join_y band0s6 (Clear.join_y band0s7 band0s8)))) (Clear.join_y (Clear.join_y (Clear.join_y band0s9 band0s10) (Clear.join_y band0s11 (Clear.join_y band0s12 band0s13))) (Clear.join_y (Clear.join_y band0s14 band0s15) (Clear.join_y band0s16 (Clear.join_y band0s17 band0s18))))) (Clear.join_y (Clear.join_y (Clear.join_y (Clear.join_y band0s19 band0s20) (Clear.join_y band0s21 (Clear.join_y band0s22 band0s23))) (Clear.join_y (Clear.join_y band0s24 band0s25) (Clear.join_y band0s26 (Clear.join_y band0s27 band0s28)))) (Clear.join_y (Clear.join_y (Clear.join_y band0s29 band0s30) (Clear.join_y band0s31 (Clear.join_y band0s32 band0s33))) (Clear.join_y (Clear.join_y band0s34 band0s35) (Clear.join_y band0s36 (Clear.join_y band0s37 band0s38)))))) (Clear.join_x (Clear.join_y (Clear.join_y band1s0 band1s1) (Clear.join_y band1s2 band1s3)) (Clear.join_y band2s0 band2s1))) (Clear.join_x (Clear.join_x band3s0 band4s0) (Clear.join_x band5s0 band6s0))) (Clear.join_x (Clear.join_x (Clear.join_x band7s0 band8s0) (Clear.join_x band9s0 band10s0)) (Clear.join_x (Clear.join_x band11s0 (Clear.join_y band12s0 band12s1)) (Clear.join_x band13s0 (Clear.join_y band14s0 band14s1))))) (Clear.join_x (Clear.join_x (Clear.join_x (Clear.join_x band15s0 (Clear.join_y band16s0 band16s1)) (Clear.join_x band17s0 band18s0)) (Clear.join_x (Clear.join_x band19s0 (Clear.join_y band20s0 band20s1)) (Clear.join_x band21s0 band22s0))) (Clear.join_x (Clear.join_x (Clear.join_x band23s0 band24s0) (Clear.join_x band25s0 band26s0)) (Clear.join_x (Clear.join_x band27s0 band28s0) (Clear.join_x band29s0 band30s0)))))

/-- Every increasing completion at the initial segment (3,5,17,383) is impossible. -/
theorem excludeTail {x y u v : ℕ}
    (hdx : 383 < x) (hxy : x < y) (hyu : y < u) (huv : u < v)
    (hp : ∀ p ∈ [x,y,u,v], Nat.Prime p)
    (he : 3*5*17*383*x*y*u*v =
      2*(3-1)*(5-1)*(17-1)*(383-1)*(x-1)*(y-1)*(u-1)*(v-1)+3) : False := by
  have hcap := fifth_le (c:=17) (d:=383) checked383 hxy hyu huv hp he
  change x ≤ 2480 at hcap
  have hx : 770 < x := by
    have hlow : 97792 < (97792-97665)*x := by
      have hmin : ∀ q ∈ [y,u,v], x < q := by
        intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        omega
      refine Zed08.lowerNext (x:=x) (P:=97665) (T:=97792) (qs:=[y,u,v])
        (by decide) (by decide) (by decide) ((hp x (by simp)).odd_of_ne_two (by omega))
        (by omega) hmin (by simp) ?_
      simp only [List.prod_cons,List.prod_nil,Zed08.mProd_cons,mul_one,
        show Zed08.mProd [] = 1 by rfl,← mul_assoc]
      change 97665*x*y*u*v = 97792*(x-1)*(y-1)*(u-1)*(v-1)+3 at he
      omega
    omega
  exact cleared.elim hx hcap (by omega) hxy hyu huv hp he

/-- The equivalent ordered-tail formulation used by the support search. -/
theorem noTail {x y u v : ℕ} (h : Z12Pair.Tail 97665 97792 383 4 [x,y,u,v]) : False := by
  have hxy : x < y ∧ y < u ∧ u < v := by
    have h' := h.1
    simp [List.pairwise_cons] at h'
    omega
  apply Z12Row17D383.excludeTail (h.2.1 x List.mem_cons_self).2.2 hxy.1 hxy.2.1 hxy.2.2
    (fun p hp => (h.2.1 p hp).1)
  have he := h.2.2.2
  simp only [List.prod_cons,List.prod_nil,Zed08.mProd_cons,mul_one,
    show Zed08.mProd [] = 1 by rfl,← mul_assoc] at he
  exact he

end Z12Row17D383

open Z12Branch

theorem solved383 : Solved 17 383 := by
  apply of_noTail (by decide) (by decide)
  intro n x y u v _ _ _ _ _ _ _ _ ht
  exact Z12Row17D383.noTail ht

end Conjectures.OddPerfect.ZelinskyZ12First373Or383Or389
