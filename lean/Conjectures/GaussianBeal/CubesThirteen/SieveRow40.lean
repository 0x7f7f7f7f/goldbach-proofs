import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j40 : List Task := [
  (208,116231887500697,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok40 : j40.all run = true := by decide +kernel

end CubesThirteen.Scan
