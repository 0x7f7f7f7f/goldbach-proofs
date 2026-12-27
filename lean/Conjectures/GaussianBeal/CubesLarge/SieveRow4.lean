import Conjectures.GaussianBeal.CubesLarge.SieveDefs

namespace CubesLarge.Scan

def j4 : List Task := [
  (558,471888988650616749761066454,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok4 : j4.all run = true := by decide +kernel

end CubesLarge.Scan
