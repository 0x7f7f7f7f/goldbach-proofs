import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j8 : List Task := [
  (96,107159843608216,1855432949787)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok8 : j8.all run = true := by decide +kernel

end CubesThirteen.Scan
