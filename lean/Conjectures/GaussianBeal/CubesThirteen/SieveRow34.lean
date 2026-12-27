import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j34 : List Task := [
  (192,120559050524249,1786712948761)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok34 : j34.all run = true := by decide +kernel

end CubesThirteen.Scan
