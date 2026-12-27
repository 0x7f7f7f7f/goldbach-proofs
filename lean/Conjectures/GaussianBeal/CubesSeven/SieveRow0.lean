import Conjectures.GaussianBeal.CubesSeven.SieveDefs

namespace CubesSeven.Scan

def j0 : List Task := [
  (128,1627,0),
  (256,103897,0),
  (384,7169627,36752018465874224918425310263474891799827830166375822211090593499),
  (512,6378903,0),
  (513,369098752,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok0 : j0.all run = true := by decide +kernel

end CubesSeven.Scan
