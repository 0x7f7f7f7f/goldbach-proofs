import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j6 : List Task := [
  (80,120702931924509,0),
  (81,33837514325271511040,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok6 : j6.all run = true := by decide +kernel

end CubesThirteen.Scan
