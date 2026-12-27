import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j15 : List Task := [
  (128,115956977325530,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok15 : j15.all run = true := by decide +kernel

end CubesThirteen.Scan
