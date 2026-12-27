import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j42 : List Task := [
  (210,7798538601902265525530793990544531109445632,0),
  (211,2319812718531949541675111557593973157298106793984,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok42 : j42.all run = true := by decide +kernel

end CubesThirteen.Scan
