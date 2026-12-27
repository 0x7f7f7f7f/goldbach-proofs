import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j0 : List Task := [
  (8,1687,0),
  (16,92184,0),
  (24,6391319,7602205)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok0 : j0.all run = true := by decide +kernel

end CubesThirteen.Scan
