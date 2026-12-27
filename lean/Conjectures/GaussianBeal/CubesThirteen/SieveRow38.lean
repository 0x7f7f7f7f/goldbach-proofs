import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j38 : List Task := [
  (201,33896586895316012203648221184,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok38 : j38.all run = true := by decide +kernel

end CubesThirteen.Scan
