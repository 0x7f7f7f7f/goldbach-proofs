import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j72 : List Task := [
  (304,111561095091673,0),
  (305,1871648998814067458048,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok72 : j72.all run = true := by decide +kernel

end CubesThirteen.Scan
