import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j1 : List Task := [
  (32,392009240,0),
  (40,31564379869,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok1 : j1.all run = true := by decide +kernel

end CubesThirteen.Scan
