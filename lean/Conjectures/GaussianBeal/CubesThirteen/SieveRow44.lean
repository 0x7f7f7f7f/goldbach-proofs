import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j44 : List Task := [
  (217,31419800196276729267770884096,37138319238173839950841118720)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok44 : j44.all run = true := by decide +kernel

end CubesThirteen.Scan
