import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j65 : List Task := [
  (273,33954029317285097573839798272,0),
  (274,29769828203643222149430532676400447488,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok65 : j65.all run = true := by decide +kernel

end CubesThirteen.Scan
