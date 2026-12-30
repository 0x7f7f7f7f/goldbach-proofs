import Mathlib
import Conjectures.OddPerfect.ZelinskyZ12Tail257Middle75013Part75013.Rows

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem Conjectures.OddPerfect.ZelinskyZ12Tail257Middle75013Part75013 : (∀ (x : ℕ) (ps : List (ℕ × ℕ)), (x,ps) ∈ [(75013,[(518729,518984),(548397,564454),(567639,569883),(571920,577083),(1019010,1048005)])] → ∀ p ∈ ps,
 ∀ y u v : ℕ, p.1 ≤ y → y ≤ p.2 → 75000 ≤ x → x < y → y < u → u < v →
 x.Prime → y.Prime → u.Prime → v.Prime →
 65535*x*y*u*v ≠ 65536*(x-1)*(y-1)*(u-1)*(v-1)+3) :=
  Conjectures.OddPerfect.ZelinskyZ12Tail257Middle75013Part75013.Z12Delta.clear Conjectures.OddPerfect.ZelinskyZ12Tail257Middle75013Part75013.checked
