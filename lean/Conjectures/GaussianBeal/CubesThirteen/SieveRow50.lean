import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j50 : List Task := [
  (233,28924883593070289578862051328,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok50 : j50.all run = true := by decide +kernel

end CubesThirteen.Scan
