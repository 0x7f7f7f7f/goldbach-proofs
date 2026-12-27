import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j25 : List Task := [
  (168,102967971518041,1580555042847)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok25 : j25.all run = true := by decide +kernel

end CubesThirteen.Scan
