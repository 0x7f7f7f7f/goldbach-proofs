import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j17 : List Task := [
  (136,102694134597151,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok17 : j17.all run = true := by decide +kernel

end CubesThirteen.Scan
