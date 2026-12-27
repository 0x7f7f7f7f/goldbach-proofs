import Conjectures.GaussianBeal.CubesLarge.SieveDefs

namespace CubesLarge.Scan

def j26 : List Task := [
  (628,402607787628385813,0),
  (629,102691952223643,1717992947735),
  (630,5596571,0),
  (737,1430,0),
  (738,95638,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok26 : j26.all run = true := by decide +kernel

end CubesLarge.Scan
