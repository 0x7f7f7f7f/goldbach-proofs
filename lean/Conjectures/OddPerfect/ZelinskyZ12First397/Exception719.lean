import Conjectures.OddPerfect.ZelinskyZ12First397.First719
import Conjectures.OddPerfect.ZelinskyZ12First397.Box397
import Conjectures.OddPerfect.ZelinskyZ12First397.Sweep719Part0
import Conjectures.OddPerfect.ZelinskyZ12First397.Sweep719Part1
import Conjectures.OddPerfect.ZelinskyZ12First397.Sweep719Part2
import Conjectures.OddPerfect.ZelinskyZ12First397.Sweep719Part3
import Conjectures.OddPerfect.ZelinskyZ12First397.Sweep719Part4
import Conjectures.OddPerfect.ZelinskyZ12First397.Sweep719Part5

namespace Conjectures.OddPerfect.ZelinskyZ12First397

namespace Z12Branch
open Z12Reduce Z12Pair Z12Box397 Z12Windows719

/-- All seven certified rectangles are impossible. The first six use the
last-pair congruences. The seventh uses just the lower radical bound. -/
theorem no719 {n y u v : ℕ}
    (hn : 2 ≤ n) (ho : Odd n) (hk : n.primeFactors.card = 8) (hp : Primitive n)
    (hb : ∀ p ∈ n.primeFactors, 2*rad n ≤ P n p)
    (hl : [3,5,17,397,719,y,u,v].toFinset = n.primeFactors)
    (hs : [3,5,17,397,719,y,u,v].Pairwise (· < ·))
    (hr : rad n = 72787965*y*u*v)
    (ht : Tail 101235 101376 397 4 [719,y,u,v]) : False := by
  obtain ⟨hy,hyu,huv,he⟩ := tail719 ht
  obtain ⟨r,hm,ha,hb',hlo,_⟩ := Z12Box397.restrict hn ho hk hp hb hl hs
  simp only [boxes,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pass0 _ ha hb' hy
  · exact pass1 _ ha hb' hy
  · exact pass2 _ ha hb' hy
  · exact pass3 _ ha hb' hy
  · exact pass4 _ ha hb' hy
  · exact pass5 _ ha hb' hy
  · rw [hr] at hlo
    exact Z12Root397.no_seventh ha hb' hy.2.1 hyu huv he hlo

end Z12Branch

end Conjectures.OddPerfect.ZelinskyZ12First397
