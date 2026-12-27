import Conjectures.GaussianBeal.CubesSeven.SieveDefs

namespace CubesSeven.Scan

def j7 : List Task := [
  (1667,7961909890118221830291456,0),
  (1792,7443930,0),
  (1793,111489146945536,0),
  (1794,1944336252374897131520,0),
  (1795,470989943535486935033184256,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok7 : j7.all run = true := by decide +kernel

end CubesSeven.Scan
