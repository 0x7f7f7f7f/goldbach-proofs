import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j53 : List Task := [
  (241,33896879164358180154667696128,35900379198888459675941994496)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok53 : j53.all run = true := by decide +kernel

end CubesThirteen.Scan
