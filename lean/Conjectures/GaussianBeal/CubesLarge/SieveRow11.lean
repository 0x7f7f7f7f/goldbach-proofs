import Conjectures.GaussianBeal.CubesLarge.SieveDefs

namespace CubesLarge.Scan

def j11 : List Task := [
  (566,127296704294401906499999421969171177891222,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok11 : j11.all run = true := by decide +kernel

end CubesLarge.Scan
