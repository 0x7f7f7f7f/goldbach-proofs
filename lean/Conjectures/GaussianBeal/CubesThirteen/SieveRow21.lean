import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j21 : List Task := [
  (146,9869214519914365741014989261504512,12007186485361788890976772761321472),
  (152,111556832368153,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok21 : j21.all run = true := by decide +kernel

end CubesThirteen.Scan
