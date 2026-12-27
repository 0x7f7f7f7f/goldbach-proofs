import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j5 : List Task := [
  (1025,116299527094272,0),
  (1026,7036874417766400,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok5 : j5.all run = true := by decide +kernel

end CubesEleven.Scan
