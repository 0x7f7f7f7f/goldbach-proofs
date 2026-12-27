import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j70 : List Task := [
  (296,115959140550113,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok70 : j70.all run = true := by decide +kernel

end CubesThirteen.Scan
