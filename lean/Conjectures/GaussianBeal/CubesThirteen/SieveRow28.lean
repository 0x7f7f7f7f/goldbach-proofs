import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j28 : List Task := [
  (176,107158820460060,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok28 : j28.all run = true := by decide +kernel

end CubesThirteen.Scan
