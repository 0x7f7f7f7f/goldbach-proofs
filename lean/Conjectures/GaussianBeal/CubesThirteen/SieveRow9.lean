import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j9 : List Task := [
  (97,124804209989053363257344,127504399440638686265344)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok9 : j9.all run = true := by decide +kernel

end CubesThirteen.Scan
