import Conjectures.GaussianBeal.CubesLarge.SieveDefs

namespace CubesLarge.Scan

def j12 : List Task := [
  (567,127295354277176418568462399656102852925016,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok12 : j12.all run = true := by decide +kernel

end CubesLarge.Scan
