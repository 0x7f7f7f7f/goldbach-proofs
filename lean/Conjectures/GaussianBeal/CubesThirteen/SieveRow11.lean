import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j11 : List Task := [
  (112,116024722425433,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok11 : j11.all run = true := by decide +kernel

end CubesThirteen.Scan
