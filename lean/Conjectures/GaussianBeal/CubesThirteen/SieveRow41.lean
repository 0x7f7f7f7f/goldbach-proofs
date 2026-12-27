import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j41 : List Task := [
  (209,31439449373977863114952015872,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok41 : j41.all run = true := by decide +kernel

end CubesThirteen.Scan
