import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j61 : List Task := [
  (264,111625551840919,1649273471000)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok61 : j61.all run = true := by decide +kernel

end CubesThirteen.Scan
