import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j10 : List Task := [
  (104,111560054117848,0),
  (105,7666201023324683176509440,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok10 : j10.all run = true := by decide +kernel

end CubesThirteen.Scan
