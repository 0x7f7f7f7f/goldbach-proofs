import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j57 : List Task := [
  (250,9541123293796466710670805247613635571744768,0),
  (251,579819375161796201679928675088857399155490816,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok57 : j57.all run = true := by decide +kernel

end CubesThirteen.Scan
