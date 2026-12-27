import Conjectures.GaussianBeal.CubesLarge.SieveDefs

namespace CubesLarge.Scan

def j15 : List Task := [
  (570,7917296747475970560348008437876116,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok15 : j15.all run = true := by decide +kernel

end CubesLarge.Scan
