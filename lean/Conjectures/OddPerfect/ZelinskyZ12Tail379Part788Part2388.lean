import Mathlib
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.SpanProof

theorem Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388 : (∀ x y u v : ℕ, 788 ≤ x → x < 2388 → x < y → y < u → u < v →
 x.Prime → y.Prime → u.Prime → v.Prime →
 96645*x*y*u*v ≠ 96768*(x-1)*(y-1)*(u-1)*(v-1)+3) := by
  intro x y u v hx hx' hxy hyu huv px py pu pv
  exact Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.interval379.exclude (by decide) (by decide) (by decide)
    (by decide) (by decide) hx hx' hxy hyu huv px py pu pv
