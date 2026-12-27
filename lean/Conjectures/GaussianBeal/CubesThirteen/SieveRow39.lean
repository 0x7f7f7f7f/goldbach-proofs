import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j39 : List Task := [
  (202,8500880183158072237248781714024370890866688,0),
  (203,36238710947612262604995542193053587447218176000,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok39 : j39.all run = true := by decide +kernel

end CubesThirteen.Scan
