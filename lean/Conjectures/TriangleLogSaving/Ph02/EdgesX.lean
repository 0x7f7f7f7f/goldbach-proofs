import Conjectures.TriangleLogSaving.Ph02.DataX

namespace PH2
open PBGuard Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 28000000 in
theorem validPairX : allPairs gX (edgeTest pkX 0) = true := by decide +kernel

end PH2
