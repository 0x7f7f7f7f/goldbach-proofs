import Mathlib
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3049Part3989.SpanProof

theorem Conjectures.OddPerfect.ZelinskyZ12Tail283Part3049Part3989 : (∀ x y u v : ℕ, 3049 ≤ x → x < 3989 → x < y → y < u → u < v →
 x.Prime → y.Prime → u.Prime → v.Prime →
 72165*x*y*u*v ≠ 72192*(x-1)*(y-1)*(u-1)*(v-1)+3) := by
  intro x y u v hx hx' hxy hyu huv px py pu pv
  exact Conjectures.OddPerfect.ZelinskyZ12Tail283Part3049Part3989.interval283.exclude (by decide) (by decide) (by decide)
    (by decide) (by decide) hx hx' hxy hyu huv px py pu pv
