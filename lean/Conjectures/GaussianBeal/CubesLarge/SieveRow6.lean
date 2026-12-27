import Conjectures.GaussianBeal.CubesLarge.SieveDefs

namespace CubesLarge.Scan

def j6 : List Task := [
  (560,2168104302613942542613966591447,0),
  (561,113482454033425835903871426066198,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok6 : j6.all run = true := by decide +kernel

end CubesLarge.Scan
