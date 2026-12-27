import Conjectures.OddPerfect.ZelinskyZ12First103.Gen103Data

namespace Conjectures.OddPerfect.ZelinskyZ12First103
open Conjectures.OddPerfect.ZelinskyZ12First313

namespace Z12Gen.Example103
open Z12Reduce

set_option maxRecDepth 8000 in
set_option maxHeartbeats 30000000 in
theorem numerical_check : Checked := by
  unfold Checked
  decide +kernel

theorem restrict103 {n y u v : ℕ}
    (hn : 2 ≤ n) (ho : Odd n) (hk : n.primeFactors.card = 8) (hpr : Primitive n)
    (hb : ∀ p ∈ n.primeFactors, 2*rad n ≤ P n p)
    (hl : [3,5,19,103,1399,y,u,v].toFinset = n.primeFactors)
    (hord : [3,5,19,103,1399,y,u,v].Pairwise (· < ·)) :
    ∃ r ∈ boxes, r.y0 ≤ y ∧ y ≤ r.y1 ∧ r.lo ≤ rad n ∧ rad n ≤ r.hi :=
  restrict_checked numerical_check hn ho hk hpr hb hl hord

end Z12Gen.Example103

end Conjectures.OddPerfect.ZelinskyZ12First103
