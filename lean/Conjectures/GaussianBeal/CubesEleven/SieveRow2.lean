import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j2 : List Task := [
  (512,7964311,0),
  (513,385875968,0),
  (640,6403608,0),
  (641,27246198784,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok2 : j2.all run = true := by decide +kernel

end CubesEleven.Scan
