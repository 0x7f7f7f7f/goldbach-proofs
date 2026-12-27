import Conjectures.GaussianBeal.CubesSeven.SieveDefs

namespace CubesSeven.Scan

def j19 : List Task := [
  (2949,9540868905201171476567046934541363841073152,0),
  (3072,5871065,41738749052889219132562990904059970281746641803342427259721062233)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok19 : j19.all run = true := by decide +kernel

end CubesSeven.Scan
