import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j63 : List Task := [
  (266,2249601679782586603520418159285638266880,1871560157473342034436549570307177840640)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok63 : j63.all run = true := by decide +kernel

end CubesThirteen.Scan
