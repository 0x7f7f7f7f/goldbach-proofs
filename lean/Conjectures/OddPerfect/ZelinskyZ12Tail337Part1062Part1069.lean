import Mathlib
import Conjectures.OddPerfect.ZelinskyZ12Tail337Part1062Part1069.SpanProof

theorem Conjectures.OddPerfect.ZelinskyZ12Tail337Part1062Part1069 : (∀ x y u v : ℕ, 1062 ≤ x → x < 1069 → x < y → y < u → u < v →
 x.Prime → y.Prime → u.Prime → v.Prime →
 85935*x*y*u*v ≠ 86016*(x-1)*(y-1)*(u-1)*(v-1)+3) := by
  intro x y u v hx hx' hxy hyu huv px py pu pv
  exact Conjectures.OddPerfect.ZelinskyZ12Tail337Part1062Part1069.interval337.exclude (by decide) (by decide) (by decide)
    (by decide) (by decide) hx hx' hxy hyu huv px py pu pv
