import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j33 : List Task := [
  (186,10935176410366995457898937363195077939167232,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok33 : j33.all run = true := by decide +kernel

end CubesThirteen.Scan
