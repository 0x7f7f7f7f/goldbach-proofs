import Mathlib
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.SpanProof

theorem Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061 : (∀ x y u v : ℕ, 2834 ≤ x → x < 6061 → x < y → y < u → u < v →
 x.Prime → y.Prime → u.Prime → v.Prime →
 74715*x*y*u*v ≠ 74752*(x-1)*(y-1)*(u-1)*(v-1)+3) := by
  intro x y u v hx hx' hxy hyu huv px py pu pv
  exact Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.interval293.exclude (by decide) (by decide) (by decide)
    (by decide) (by decide) hx hx' hxy hyu huv px py pu pv
