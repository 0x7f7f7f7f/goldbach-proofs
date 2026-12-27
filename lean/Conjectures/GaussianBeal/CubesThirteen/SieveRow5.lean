import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j5 : List Task := [
  (72,116165349316059,1649275306008),
  (73,475129760687587328,414331165718085632)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok5 : j5.all run = true := by decide +kernel

end CubesThirteen.Scan
