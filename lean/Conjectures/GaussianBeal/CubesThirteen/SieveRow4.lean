import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j4 : List Task := [
  (64,116107333961240,0),
  (65,7318349394477056,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok4 : j4.all run = true := by decide +kernel

end CubesThirteen.Scan
