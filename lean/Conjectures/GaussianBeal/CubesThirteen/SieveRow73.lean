import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j73 : List Task := [
  (312,1606827484758,1649274257433)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok73 : j73.all run = true := by decide +kernel

end CubesThirteen.Scan
