import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j16 : List Task := [
  (129,31381425876058211134488969216,0),
  (130,2059932225370872777432142708736,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok16 : j16.all run = true := by decide +kernel

end CubesThirteen.Scan
