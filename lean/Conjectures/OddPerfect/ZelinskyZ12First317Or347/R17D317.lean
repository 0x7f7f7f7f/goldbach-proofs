import Conjectures.OddPerfect.ZelinskyZ12First317Or347.R17D317Check0
import Conjectures.OddPerfect.ZelinskyZ12First317Or347.R17D317Check1
import Conjectures.OddPerfect.ZelinskyZ12First317Or347.R17D317Check2
import Conjectures.OddPerfect.ZelinskyZ12First317Or347.R17D317Check3
import Conjectures.OddPerfect.ZelinskyZ12First317Or347.R17D317Check4

namespace Conjectures.OddPerfect.ZelinskyZ12First317Or347
open Conjectures.OddPerfect.ZelinskyZ12First313

namespace Z12Row17D317
open Z12Bands

set_option maxHeartbeats 3500000 in
private theorem checked317 : Z12Pair.cert 17 317 = true := by decide +kernel

theorem cleared : Clear 80835 80896 1326 4704 0 0 :=
  (Clear.join_x (Clear.join_x (Clear.join_x (Clear.join_x (Clear.join_x (Clear.join_x (Clear.join_y (Clear.join_y band0s0 band0s1) (Clear.join_y band0s2 band0s3)) (Clear.join_y (Clear.join_y band1s0 band1s1) (Clear.join_y band1s2 band1s3))) (Clear.join_x (Clear.join_y band2s0 band2s1) (Clear.join_y band3s0 band3s1))) (Clear.join_x (Clear.join_x (Clear.join_y band4s0 band4s1) (Clear.join_y band5s0 band5s1)) (Clear.join_x (Clear.join_y band6s0 band6s1) (Clear.join_y band7s0 band7s1)))) (Clear.join_x (Clear.join_x (Clear.join_x (Clear.join_y band8s0 band8s1) band9s0) (Clear.join_x band10s0 band11s0)) (Clear.join_x (Clear.join_x band12s0 band13s0) (Clear.join_x band14s0 band15s0)))) (Clear.join_x (Clear.join_x (Clear.join_x (Clear.join_x band16s0 band17s0) (Clear.join_x band18s0 band19s0)) (Clear.join_x (Clear.join_x band20s0 band21s0) (Clear.join_x band22s0 band23s0))) (Clear.join_x (Clear.join_x (Clear.join_x band24s0 band25s0) (Clear.join_x band26s0 band27s0)) (Clear.join_x (Clear.join_x (Clear.join_y band28s0 band28s1) band29s0) (Clear.join_x (Clear.join_y band30s0 band30s1) band31s0))))) (Clear.join_x (Clear.join_x (Clear.join_x (Clear.join_x (Clear.join_x band32s0 (Clear.join_y band33s0 band33s1)) (Clear.join_x band34s0 band35s0)) (Clear.join_x (Clear.join_x (Clear.join_y band36s0 band36s1) band37s0) (Clear.join_x band38s0 band39s0))) (Clear.join_x (Clear.join_x (Clear.join_x (Clear.join_y band40s0 band40s1) band41s0) (Clear.join_x band42s0 (Clear.join_y band43s0 band43s1))) (Clear.join_x (Clear.join_x band44s0 band45s0) (Clear.join_x band46s0 band47s0)))) (Clear.join_x (Clear.join_x (Clear.join_x (Clear.join_x band48s0 band49s0) (Clear.join_x band50s0 band51s0)) (Clear.join_x (Clear.join_x band52s0 band53s0) (Clear.join_x band54s0 band55s0))) (Clear.join_x (Clear.join_x (Clear.join_x band56s0 band57s0) (Clear.join_x band58s0 band59s0)) (Clear.join_x (Clear.join_x band60s0 band61s0) (Clear.join_x band62s0 (Clear.join_x band63s0 band64s0)))))))

/-- Every increasing completion at the initial segment (3,5,17,317) is impossible. -/
theorem excludeTail {x y u v : ℕ}
    (hdx : 317 < x) (hxy : x < y) (hyu : y < u) (huv : u < v)
    (hp : ∀ p ∈ [x,y,u,v], Nat.Prime p)
    (he : 3*5*17*317*x*y*u*v =
      2*(3-1)*(5-1)*(17-1)*(317-1)*(x-1)*(y-1)*(u-1)*(v-1)+3) : False := by
  have hcap := fifth_le (c:=17) (d:=317) checked317 hxy hyu huv hp he
  change x ≤ 4704 at hcap
  have hx : 1326 < x := by
    have hlow : 80896 < (80896-80835)*x := by
      have hmin : ∀ q ∈ [y,u,v], x < q := by
        intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        omega
      refine Zed08.lowerNext (x:=x) (P:=80835) (T:=80896) (qs:=[y,u,v])
        (by decide) (by decide) (by decide) ((hp x (by simp)).odd_of_ne_two (by omega))
        (by omega) hmin (by simp) ?_
      simp only [List.prod_cons,List.prod_nil,Zed08.mProd_cons,mul_one,
        show Zed08.mProd [] = 1 by rfl,← mul_assoc]
      change 80835*x*y*u*v = 80896*(x-1)*(y-1)*(u-1)*(v-1)+3 at he
      omega
    omega
  exact cleared.elim hx hcap (by omega) hxy hyu huv hp he

/-- The equivalent ordered-tail formulation used by the support search. -/
theorem noTail {x y u v : ℕ} (h : Z12Pair.Tail 80835 80896 317 4 [x,y,u,v]) : False := by
  have hxy : x < y ∧ y < u ∧ u < v := by
    have h' := h.1
    simp [List.pairwise_cons] at h'
    omega
  apply Z12Row17D317.excludeTail (h.2.1 x List.mem_cons_self).2.2 hxy.1 hxy.2.1 hxy.2.2
    (fun p hp => (h.2.1 p hp).1)
  have he := h.2.2.2
  simp only [List.prod_cons,List.prod_nil,Zed08.mProd_cons,mul_one,
    show Zed08.mProd [] = 1 by rfl,← mul_assoc] at he
  exact he

end Z12Row17D317

open Z12Branch

theorem solved317 : Solved 17 317 := by
  apply of_noTail (by decide) (by decide)
  intro n x y u v _ _ _ _ _ _ _ _ ht
  exact Z12Row17D317.noTail ht

end Conjectures.OddPerfect.ZelinskyZ12First317Or347
