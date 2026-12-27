import Conjectures.TriangleLogSaving.Ph02.DataY

namespace PH2
open PBGuard Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 28000000 in
theorem validPairY : allPairs gY (edgeTest pkY 1) = true := by decide +kernel

end PH2
