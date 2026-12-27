import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j0 : List Task := [
  (128,1496,0),
  (256,95767,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok0 : j0.all run = true := by decide +kernel

end CubesEleven.Scan
