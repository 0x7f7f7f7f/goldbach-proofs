import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j66 : List Task := [
  (280,111562201855515,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok66 : j66.all run = true := by decide +kernel

end CubesThirteen.Scan
