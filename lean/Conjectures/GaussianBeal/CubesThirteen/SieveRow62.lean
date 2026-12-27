import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j62 : List Task := [
  (265,30183697007547007421426696192,30948623764077392648971747328)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok62 : j62.all run = true := by decide +kernel

end CubesThirteen.Scan
