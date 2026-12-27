import Conjectures.OddPerfect.ZelinskyZ12First313.Branch
import Conjectures.OddPerfect.ZelinskyZ12First313.Bands

namespace Conjectures.OddPerfect.ZelinskyZ12First349Or359Or367
open Conjectures.OddPerfect.ZelinskyZ12First313

open Z12Pair Zed08

theorem fifth_le {c d x y u v : ℕ} (hc : cert c d = true)
    (hxy : x < y) (hyu : y < u) (huv : u < v)
    (hp : ∀ p ∈ [x,y,u,v], Nat.Prime p)
    (he : 3*5*c*d*x*y*u*v =
      2*(3-1)*(5-1)*(c-1)*(d-1)*(x-1)*(y-1)*(u-1)*(v-1)+3) :
    x ≤ cutoff c d := by
  simp only [cert, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hp₀,ht,hpt,ht₂,hm⟩,hc⟩ := hc
  by_contra! hx
  apply band_sound (l:=[x,y,u,v]) hc hp₀ ht hpt ht₂ hm
  refine ⟨?_,?_,rfl,?_⟩
  · simp [List.pairwise_cons]
    omega
  · intro p h
    have hpr := hp p h
    have hm' : cutoff c d < p := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      omega
    exact ⟨hpr,hpr.odd_of_ne_two (by omega),hm'⟩
  · simp only [List.prod_cons,List.prod_nil,mProd_cons,mul_one,show mProd [] = 1 by rfl,
      ← mul_assoc]
    exact he

end Conjectures.OddPerfect.ZelinskyZ12First349Or359Or367
