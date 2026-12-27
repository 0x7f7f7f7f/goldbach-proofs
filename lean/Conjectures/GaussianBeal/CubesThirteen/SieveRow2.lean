import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j2 : List Task := [
  (48,2569956857240,1855432949787)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok2 : j2.all run = true := by decide +kernel

end CubesThirteen.Scan
