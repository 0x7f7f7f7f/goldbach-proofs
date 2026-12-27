import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j32 : List Task := [
  (185,28963560294495435853924401152,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok32 : j32.all run = true := by decide +kernel

end CubesThirteen.Scan
