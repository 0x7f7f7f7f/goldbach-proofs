import Conjectures.OddPerfect.ZelinskyZ12First373Or383Or389.R17D389Data

namespace Conjectures.OddPerfect.ZelinskyZ12First373Or383Or389
open Conjectures.OddPerfect.ZelinskyZ12First313

namespace Z12Row17D389
open Z12Bands

set_option maxHeartbeats 9500000 in
theorem band25s0 : Clear 99195 99328 1873 2387 0 0 := by
  exact sound (cut := cut) (w := witness) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

end Z12Row17D389

end Conjectures.OddPerfect.ZelinskyZ12First373Or383Or389
