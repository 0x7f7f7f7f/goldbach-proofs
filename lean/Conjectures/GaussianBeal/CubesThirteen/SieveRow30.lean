import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j30 : List Task := [
  (178,176128594719050630727494321204293906989056,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok30 : j30.all run = true := by decide +kernel

end CubesThirteen.Scan
