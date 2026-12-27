import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j62 : List Task := [
  (4224,6133530,36774904878437220165173354823657579930593753636952745997736691420)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok62 : j62.all run = true := by decide +kernel

end CubesEleven.Scan
