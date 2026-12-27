import Mathlib
import Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.Interval

open Conjectures.OddPerfect.ZelinskyZ12Tail353Middle

theorem Conjectures.OddPerfect.ZelinskyZ12Tail353Middle : (∀ x y u v : ℕ, 930 ≤ x → x < 2787 → x < y → y < u → u < v →
 x.Prime → y.Prime → u.Prime → v.Prime →
 90015*x*y*u*v ≠ 90112*(x-1)*(y-1)*(u-1)*(v-1)+3) := by
  intro x y u v hx hx' hxy hyu huv px py pu pv
  exact SmallRows.span353.exclude (by decide) (by decide) (by decide)
    (by decide) (by decide) hx hx' hxy hyu huv px py pu pv
