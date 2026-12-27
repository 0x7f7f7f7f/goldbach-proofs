import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j71 : List Task := [
  (297,491557796121252056432377856,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok71 : j71.all run = true := by decide +kernel

end CubesThirteen.Scan
