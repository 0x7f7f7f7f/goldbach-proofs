import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j13 : List Task := [
  (120,107298339264157,1717992947737)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok13 : j13.all run = true := by decide +kernel

end CubesThirteen.Scan
