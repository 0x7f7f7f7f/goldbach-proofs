import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j49 : List Task := [
  (232,107296208033243,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok49 : j49.all run = true := by decide +kernel

end CubesThirteen.Scan
