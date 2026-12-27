import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j47 : List Task := [
  (225,28943924321167421047012589568,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok47 : j47.all run = true := by decide +kernel

end CubesThirteen.Scan
