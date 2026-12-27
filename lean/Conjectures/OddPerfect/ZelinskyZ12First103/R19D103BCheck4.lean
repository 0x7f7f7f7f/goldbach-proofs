import Conjectures.OddPerfect.ZelinskyZ12First103.R19D103BData

namespace Conjectures.OddPerfect.ZelinskyZ12First103
open Conjectures.OddPerfect.ZelinskyZ12First313

namespace Z12Row19D103B
open Z12Bands

set_option maxHeartbeats 9500000 in
theorem band4s2 : Clear 29355 29376 1433 1439 55889 58699 := by
  exact sound (cut := cut) (w := witness) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 9500000 in
theorem band4s3 : Clear 29355 29376 1433 1439 58699 64483 := by
  exact sound (cut := cut) (w := witness) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 9500000 in
theorem band4s4 : Clear 29355 29376 1433 1439 64483 74887 := by
  exact sound (cut := cut) (w := witness) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 9500000 in
theorem band4s5 : Clear 29355 29376 1433 1439 74887 94079 := by
  exact sound (cut := cut) (w := witness) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 9500000 in
theorem band4s6 : Clear 29355 29376 1433 1439 94079 0 := by
  exact sound (cut := cut) (w := witness) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

end Z12Row19D103B

end Conjectures.OddPerfect.ZelinskyZ12First103
