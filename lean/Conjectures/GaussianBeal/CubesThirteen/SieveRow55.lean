import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j55 : List Task := [
  (248,111627732346520,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok55 : j55.all run = true := by decide +kernel

end CubesThirteen.Scan
