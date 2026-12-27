import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j56 : List Task := [
  (249,27745269723574353801628352512,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok56 : j56.all run = true := by decide +kernel

end CubesThirteen.Scan
