import Conjectures.TriangleLogSaving.Ph02.DataX

namespace PH2
open PBGuard Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 28000000 in
theorem orth0X : checks tX pkX 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 28000000 in
theorem orth1X : checks tX pkX 1 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 28000000 in
theorem orth2X : checks tX pkX 2 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 28000000 in
theorem orth3X : checks tX pkX 3 = true := by decide +kernel

end PH2
