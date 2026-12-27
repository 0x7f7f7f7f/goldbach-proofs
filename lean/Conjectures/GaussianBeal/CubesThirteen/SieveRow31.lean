import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j31 : List Task := [
  (184,116163185575899,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok31 : j31.all run = true := by decide +kernel

end CubesThirteen.Scan
