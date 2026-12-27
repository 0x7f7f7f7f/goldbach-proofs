import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j23 : List Task := [
  (160,107231817590449,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok23 : j23.all run = true := by decide +kernel

end CubesThirteen.Scan
