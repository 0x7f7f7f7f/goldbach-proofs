import Conjectures.TriangleLogSaving.Ph02.DataY

namespace PH2
open PBGuard Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 28000000 in
theorem orth0Y : checks tY pkY 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 28000000 in
theorem orth1Y : checks tY pkY 1 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 28000000 in
theorem orth2Y : checks tY pkY 2 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 28000000 in
theorem orth3Y : checks tY pkY 3 = true := by decide +kernel

end PH2
