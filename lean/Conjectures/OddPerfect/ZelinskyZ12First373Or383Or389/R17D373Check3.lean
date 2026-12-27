import Conjectures.OddPerfect.ZelinskyZ12First373Or383Or389.R17D373Data

namespace Conjectures.OddPerfect.ZelinskyZ12First373Or383Or389
open Conjectures.OddPerfect.ZelinskyZ12First313

namespace Z12Row17D373
open Z12Bands

set_option maxHeartbeats 9500000 in
theorem band28s0 : Clear 95115 95232 1997 2655 0 0 := by
  exact sound (cut := cut) (w := witness) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

end Z12Row17D373

end Conjectures.OddPerfect.ZelinskyZ12First373Or383Or389
