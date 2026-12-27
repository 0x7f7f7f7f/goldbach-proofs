import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j68 : List Task := [
  (288,120421661910622,1649274257445)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok68 : j68.all run = true := by decide +kernel

end CubesThirteen.Scan
