import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j67 : List Task := [
  (281,29021588291150827607323312128,0),
  (282,8581439966407513197769525892743168,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok67 : j67.all run = true := by decide +kernel

end CubesThirteen.Scan
