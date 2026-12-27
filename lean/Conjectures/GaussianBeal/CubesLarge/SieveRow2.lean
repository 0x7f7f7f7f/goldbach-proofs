import Conjectures.GaussianBeal.CubesLarge.SieveDefs

namespace CubesLarge.Scan

def j2 : List Task := [
  (554,24614521990828631513,0),
  (555,1724057134451279107544,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok2 : j2.all run = true := by decide +kernel

end CubesLarge.Scan
