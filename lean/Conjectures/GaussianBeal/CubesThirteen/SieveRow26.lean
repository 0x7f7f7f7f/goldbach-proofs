import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j26 : List Task := [
  (169,30162809762708280583531790336,29710683724846055569601069056)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok26 : j26.all run = true := by decide +kernel

end CubesThirteen.Scan
