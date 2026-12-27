import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j3 : List Task := [
  (56,107159893419610,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok3 : j3.all run = true := by decide +kernel

end CubesThirteen.Scan
