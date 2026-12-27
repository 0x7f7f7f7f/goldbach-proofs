import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j19 : List Task := [
  (144,102899252041305,1855431901221)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok19 : j19.all run = true := by decide +kernel

end CubesThirteen.Scan
