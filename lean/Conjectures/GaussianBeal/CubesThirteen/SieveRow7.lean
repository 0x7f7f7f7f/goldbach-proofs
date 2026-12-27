import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j7 : List Task := [
  (88,107226449426075,0),
  (89,2023834355947194548224,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok7 : j7.all run = true := by decide +kernel

end CubesThirteen.Scan
