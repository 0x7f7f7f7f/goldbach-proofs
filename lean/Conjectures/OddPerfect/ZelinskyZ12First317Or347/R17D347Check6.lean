import Conjectures.OddPerfect.ZelinskyZ12First317Or347.R17D347Data

namespace Conjectures.OddPerfect.ZelinskyZ12First317Or347
open Conjectures.OddPerfect.ZelinskyZ12First313

namespace Z12Row17D347
open Z12Bands

set_option maxHeartbeats 9500000 in
theorem band32s0 : Clear 88485 88576 2029 2297 0 0 := by
  exact sound (cut := cut) (w := witness) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 9500000 in
theorem band33s0 : Clear 88485 88576 2297 2719 0 0 := by
  exact sound (cut := cut) (w := witness) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 9500000 in
theorem band34s0 : Clear 88485 88576 2719 3293 0 0 := by
  exact sound (cut := cut) (w := witness) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

end Z12Row17D347

end Conjectures.OddPerfect.ZelinskyZ12First317Or347
