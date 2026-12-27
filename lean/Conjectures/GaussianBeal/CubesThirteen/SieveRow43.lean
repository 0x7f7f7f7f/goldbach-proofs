import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j43 : List Task := [
  (216,120355090437787,1786712686615)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok43 : j43.all run = true := by decide +kernel

end CubesThirteen.Scan
