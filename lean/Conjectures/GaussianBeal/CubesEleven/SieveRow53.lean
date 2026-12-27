import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j53 : List Task := [
  (3840,6391190,35155531794496097322308726091965199292298021126650996912476501465)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok53 : j53.all run = true := by decide +kernel

end CubesEleven.Scan
