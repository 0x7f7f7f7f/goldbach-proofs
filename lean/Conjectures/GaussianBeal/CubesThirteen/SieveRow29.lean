import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j29 : List Task := [
  (177,27687250953749763416825790464,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok29 : j29.all run = true := by decide +kernel

end CubesThirteen.Scan
