import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j22 : List Task := [
  (153,35134526491862364735938756608,0),
  (154,486582216154392371525215570851004416,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok22 : j22.all run = true := by decide +kernel

end CubesThirteen.Scan
