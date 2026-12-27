import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j46 : List Task := [
  (219,160069218450243577315404284902938322096273942904832,128612701603749420067502803671989721938759713292288),
  (224,116093442430362,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok46 : j46.all run = true := by decide +kernel

end CubesThirteen.Scan
