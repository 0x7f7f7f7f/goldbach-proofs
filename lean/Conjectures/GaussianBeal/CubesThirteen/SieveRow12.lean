import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j12 : List Task := [
  (113,432622369609568460998705152,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok12 : j12.all run = true := by decide +kernel

end CubesThirteen.Scan
