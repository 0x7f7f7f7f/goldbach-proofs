import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j35 : List Task := [
  (193,32658032504531656949698134016,30948614319398470105209765888)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok35 : j35.all run = true := by decide +kernel

end CubesThirteen.Scan
