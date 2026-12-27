import Conjectures.OddPerfect.ZelinskyZ12First313.Branch

namespace Conjectures.OddPerfect.ZelinskyZ12First103
open Conjectures.OddPerfect.ZelinskyZ12First313

open Z12Pair Zed08

def cutoffFor103 (c d : ℕ) : ℕ :=
  let p := 15*c*d
  let t := 16*(c-1)*(d-1)
  let w := if d=97 then 1700 else if d=103 ∨ d=397 then 1500 else 600
  max (3*t/(t-p)) ((4*t-1)/(t-p)-w)

def certFor103 (c d : ℕ) : Bool :=
  let p := 15*c*d
  let t := 16*(c-1)*(d-1)
  let m := cutoffFor103 c d
  decide (Odd p ∧ Even t ∧ p < t ∧ 2 ≤ t ∧ 256 ≤ m) && band p t m

set_option maxHeartbeats 3500000 in
theorem boundCert : certFor103 19 103 = true := by decide +kernel

theorem fifth_leFor103 {c d x y u v : ℕ} (hc : certFor103 c d = true)
    (hxy : x < y) (hyu : y < u) (huv : u < v)
    (hp : ∀ p ∈ [x,y,u,v], Nat.Prime p)
    (he : 3*5*c*d*x*y*u*v =
      2*(3-1)*(5-1)*(c-1)*(d-1)*(x-1)*(y-1)*(u-1)*(v-1)+3) :
    x ≤ cutoffFor103 c d := by
  simp only [certFor103, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hp₀,ht,hpt,ht₂,hm⟩,hc⟩ := hc
  by_contra! hx
  apply band_sound (l:=[x,y,u,v]) hc hp₀ ht hpt ht₂ hm
  refine ⟨?_,?_,rfl,?_⟩
  · simp [List.pairwise_cons]
    omega
  · intro p h
    have hpr := hp p h
    have hm' : cutoffFor103 c d < p := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      omega
    exact ⟨hpr,hpr.odd_of_ne_two (by omega),hm'⟩
  · simp only [List.prod_cons,List.prod_nil,mProd_cons,mul_one,show mProd [] = 1 by rfl,
      ← mul_assoc]
    exact he

end Conjectures.OddPerfect.ZelinskyZ12First103
