import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j37 : List Task := [
  (200,111764047758811,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok37 : j37.all run = true := by decide +kernel

end CubesThirteen.Scan
