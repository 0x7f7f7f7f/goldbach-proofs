import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j43 : List Task := [
  (3456,6653399,36749212696461869380299357332938052287491799696748112933230306772)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok43 : j43.all run = true := by decide +kernel

end CubesEleven.Scan
