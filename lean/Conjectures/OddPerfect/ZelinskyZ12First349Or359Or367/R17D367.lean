import Conjectures.OddPerfect.ZelinskyZ12First349Or359Or367.R17D367Check0
import Conjectures.OddPerfect.ZelinskyZ12First349Or359Or367.R17D367Check1
import Conjectures.OddPerfect.ZelinskyZ12First349Or359Or367.R17D367Check2
import Conjectures.OddPerfect.ZelinskyZ12First349Or359Or367.R17D367Check3

namespace Conjectures.OddPerfect.ZelinskyZ12First349Or359Or367
open Conjectures.OddPerfect.ZelinskyZ12First313

namespace Z12Row17D367
open Z12Bands

set_option maxHeartbeats 3500000 in
private theorem checked367 : Z12Pair.cert 17 367 = true := by decide +kernel

theorem cleared : Clear 93585 93696 844 2776 0 0 :=
  (Clear.join_x (Clear.join_x (Clear.join_x (Clear.join_x (Clear.join_x (Clear.join_y (Clear.join_y (Clear.join_y band0s0 (Clear.join_y band0s1 band0s2)) (Clear.join_y band0s3 (Clear.join_y band0s4 band0s5))) (Clear.join_y (Clear.join_y band0s6 (Clear.join_y band0s7 band0s8)) (Clear.join_y band0s9 (Clear.join_y band0s10 band0s11)))) (Clear.join_y (Clear.join_y band1s0 (Clear.join_y band1s1 band1s2)) (Clear.join_y (Clear.join_y band1s3 band1s4) (Clear.join_y band1s5 band1s6)))) (Clear.join_x (Clear.join_y (Clear.join_y band2s0 (Clear.join_y band2s1 band2s2)) (Clear.join_y band2s3 (Clear.join_y band2s4 band2s5))) (Clear.join_y (Clear.join_y band3s0 band3s1) (Clear.join_y band3s2 band3s3)))) (Clear.join_x (Clear.join_x (Clear.join_y band4s0 band4s1) (Clear.join_y band5s0 band5s1)) (Clear.join_x (Clear.join_y band6s0 band6s1) band7s0))) (Clear.join_x (Clear.join_x (Clear.join_x band8s0 band9s0) (Clear.join_x band10s0 band11s0)) (Clear.join_x (Clear.join_x band12s0 band13s0) (Clear.join_x band14s0 band15s0)))) (Clear.join_x (Clear.join_x (Clear.join_x (Clear.join_x (Clear.join_y band16s0 band16s1) band17s0) (Clear.join_x band18s0 band19s0)) (Clear.join_x (Clear.join_x band20s0 band21s0) (Clear.join_x band22s0 band23s0))) (Clear.join_x (Clear.join_x (Clear.join_x band24s0 band25s0) (Clear.join_x band26s0 band27s0)) (Clear.join_x (Clear.join_x band28s0 band29s0) (Clear.join_x band30s0 band31s0)))))

/-- Every increasing completion at the initial segment (3,5,17,367) is impossible. -/
theorem excludeTail {x y u v : ℕ}
    (hdx : 367 < x) (hxy : x < y) (hyu : y < u) (huv : u < v)
    (hp : ∀ p ∈ [x,y,u,v], Nat.Prime p)
    (he : 3*5*17*367*x*y*u*v =
      2*(3-1)*(5-1)*(17-1)*(367-1)*(x-1)*(y-1)*(u-1)*(v-1)+3) : False := by
  have hcap := fifth_le (c:=17) (d:=367) checked367 hxy hyu huv hp he
  change x ≤ 2776 at hcap
  have hx : 844 < x := by
    have hlow : 93696 < (93696-93585)*x := by
      have hmin : ∀ q ∈ [y,u,v], x < q := by
        intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        omega
      refine Zed08.lowerNext (x:=x) (P:=93585) (T:=93696) (qs:=[y,u,v])
        (by decide) (by decide) (by decide) ((hp x (by simp)).odd_of_ne_two (by omega))
        (by omega) hmin (by simp) ?_
      simp only [List.prod_cons,List.prod_nil,Zed08.mProd_cons,mul_one,
        show Zed08.mProd [] = 1 by rfl,← mul_assoc]
      change 93585*x*y*u*v = 93696*(x-1)*(y-1)*(u-1)*(v-1)+3 at he
      omega
    omega
  exact cleared.elim hx hcap (by omega) hxy hyu huv hp he

/-- The equivalent ordered-tail formulation used by the support search. -/
theorem noTail {x y u v : ℕ} (h : Z12Pair.Tail 93585 93696 367 4 [x,y,u,v]) : False := by
  have hxy : x < y ∧ y < u ∧ u < v := by
    have h' := h.1
    simp [List.pairwise_cons] at h'
    omega
  apply Z12Row17D367.excludeTail (h.2.1 x List.mem_cons_self).2.2 hxy.1 hxy.2.1 hxy.2.2
    (fun p hp => (h.2.1 p hp).1)
  have he := h.2.2.2
  simp only [List.prod_cons,List.prod_nil,Zed08.mProd_cons,mul_one,
    show Zed08.mProd [] = 1 by rfl,← mul_assoc] at he
  exact he

end Z12Row17D367

open Z12Branch

theorem solved367 : Solved 17 367 := by
  apply of_noTail (by decide) (by decide)
  intro n x y u v _ _ _ _ _ _ _ _ ht
  exact Z12Row17D367.noTail ht

end Conjectures.OddPerfect.ZelinskyZ12First349Or359Or367
