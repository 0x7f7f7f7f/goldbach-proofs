import Mathlib
import Conjectures.OddPerfect.ZelinskyZ12Tail263Part12984Part13934.Interval

theorem Conjectures.OddPerfect.ZelinskyZ12Tail263Part12984Part13934 : (∀ x y u v : ℕ, 12984 ≤ x → x < 13934 → x < y → y < u → u < v →
 x.Prime → y.Prime → u.Prime → v.Prime →
 67065*x*y*u*v ≠ 67072*(x-1)*(y-1)*(u-1)*(v-1)+3) := by
  intro x y u v hl hu hxy hyu huv px py pu pv
  exact Conjectures.OddPerfect.ZelinskyZ12Tail263Part12984Part13934.exclude Conjectures.OddPerfect.ZelinskyZ12Tail263Part12984Part13934.covered hl hu (by omega) hxy hyu huv px py pu pv
