import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j48 : List Task := [
  (226,9541040923209164890804617810694248905834496,0),
  (227,9876042164520700503530371239248994245926959869591552,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok48 : j48.all run = true := by decide +kernel

end CubesThirteen.Scan
