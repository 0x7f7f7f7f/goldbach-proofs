import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j58 : List Task := [
  (256,111696469661342,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok58 : j58.all run = true := by decide +kernel

end CubesThirteen.Scan
