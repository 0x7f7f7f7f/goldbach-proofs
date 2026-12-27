import Conjectures.TriangleLogSaving.Ph02.DataX

namespace PH2
open PBGuard Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 28000000 in
theorem graphOkX : ouGraphCheck tX gX = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 28000000 in
theorem nofourX : ouNoFour gX = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 28000000 in
theorem indexOkX : ouIndexOK tX uX = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 28000000 in
theorem lowX : ouLowProp pkX := by
  unfold ouLowProp
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 28000000 in
theorem agreeX : ∀ e : Fin 184, mX.testBit (144*e.val+142) = badX.testBit e.val := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 28000000 in
theorem firstX : ∀ i : Fin 171, ouRM tX i.val = ouRM tbl0 i.val := by decide +kernel

end PH2
