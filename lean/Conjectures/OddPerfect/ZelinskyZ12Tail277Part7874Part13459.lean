import Mathlib
import Conjectures.OddPerfect.ZelinskyZ12Tail277Part7874Part13459.Interval

theorem Conjectures.OddPerfect.ZelinskyZ12Tail277Part7874Part13459 : (∀ x y u v : ℕ, 7874 ≤ x → x < 13459 → x < y → y < u → u < v →
 x.Prime → y.Prime → u.Prime → v.Prime →
 70635*x*y*u*v ≠ 70656*(x-1)*(y-1)*(u-1)*(v-1)+3) := by
  intro x y u v hx hx' hxy hyu huv px py pu pv
  exact Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374.Z11Compact.exclude Conjectures.OddPerfect.ZelinskyZ12Tail277Part7874Part13459.checkedInterval hx hx' (by omega)
    hxy hyu huv px py pu pv
