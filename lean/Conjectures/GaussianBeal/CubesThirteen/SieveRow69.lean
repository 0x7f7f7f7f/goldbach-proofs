import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j69 : List Task := [
  (289,30259523680685765404299100160,34662429714852099263242960896),
  (290,2059932225370872777432142708736,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok69 : j69.all run = true := by decide +kernel

end CubesThirteen.Scan
