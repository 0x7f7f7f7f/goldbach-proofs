import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j3 : List Task := [
  (768,6129305,40220186123230123931289170699788578729404647171857962735268357597)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok3 : j3.all run = true := by decide +kernel

end CubesEleven.Scan
