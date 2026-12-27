import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j27 : List Task := [
  (170,2502113131255380768954261880406068428800,2637196456601114552509322786496718045184)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok27 : j27.all run = true := by decide +kernel

end CubesThirteen.Scan
