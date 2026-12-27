import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j52 : List Task := [
  (240,116094448539290,1580554780698)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok52 : j52.all run = true := by decide +kernel

end CubesThirteen.Scan
