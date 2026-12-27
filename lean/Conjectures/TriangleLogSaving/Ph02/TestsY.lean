import Conjectures.TriangleLogSaving.Ph02.DataY

namespace PH2
open PBGuard Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 28000000 in
theorem graphOkY : ouGraphCheck tY gY = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 28000000 in
theorem nofourY : ouNoFour gY = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 28000000 in
theorem indexOkY : ouIndexOK tY uY = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 28000000 in
theorem lowY : ouLowProp pkY := by
  unfold ouLowProp
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 28000000 in
theorem agreeY : ∀ e : Fin 184, mY.testBit (144*e.val+142) = badY.testBit e.val := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 28000000 in
theorem firstY : ∀ i : Fin 171, ouRM tY i.val = ouRM tbl0 i.val := by decide +kernel

end PH2
