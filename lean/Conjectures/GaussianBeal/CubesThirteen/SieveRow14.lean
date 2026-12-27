import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j14 : List Task := [
  (121,32677705955915613758356979712,34662434437254610929907138560)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok14 : j14.all run = true := by decide +kernel

end CubesThirteen.Scan
