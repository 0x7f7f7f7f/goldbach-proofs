import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j60 : List Task := [
  (258,9551679980686159067235671099133635495723008,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok60 : j60.all run = true := by decide +kernel

end CubesThirteen.Scan
