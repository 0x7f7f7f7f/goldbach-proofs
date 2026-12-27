import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j20 : List Task := [
  (145,35115490708806007263279972352,29710679002479572699955855360)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok20 : j20.all run = true := by decide +kernel

end CubesThirteen.Scan
