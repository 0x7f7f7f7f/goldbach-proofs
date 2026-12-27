import Conjectures.OddPerfect.ZelinskyZ12First103.Half103Defs

namespace Conjectures.OddPerfect.ZelinskyZ12First103
open Conjectures.OddPerfect.ZelinskyZ12First313

namespace Z12Gen.Example103

set_option maxHeartbeats 13000000 in
theorem halfCert2 : scanIndex 2 = true := by decide +kernel

set_option maxHeartbeats 13000000 in
theorem halfCert3 : scanIndex 3 = true := by decide +kernel

end Z12Gen.Example103

end Conjectures.OddPerfect.ZelinskyZ12First103
