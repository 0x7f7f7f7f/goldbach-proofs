import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j64 : List Task := [
  (272,102830568211933,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok64 : j64.all run = true := by decide +kernel

end CubesThirteen.Scan
