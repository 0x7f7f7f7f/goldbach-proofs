import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j18 : List Task := [
  (137,31555492229640578185625075712,0),
  (138,138886968887505383801482544939008,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok18 : j18.all run = true := by decide +kernel

end CubesThirteen.Scan
