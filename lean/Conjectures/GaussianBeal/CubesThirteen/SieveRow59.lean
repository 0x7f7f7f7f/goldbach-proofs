import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j59 : List Task := [
  (257,33916245809512717424573546496,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok59 : j59.all run = true := by decide +kernel

end CubesThirteen.Scan
