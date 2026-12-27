import Mathlib
import Conjectures.TriangleLogSaving.Ph03.Data

namespace F.SixProbe
open Finset

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
theorem batch13 : (List.range' 2600 200).all check = true := by decide +kernel

end F.SixProbe
