import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j60 : List Task := [
  (3975,2397407439496972957284162694324511488703343844152978702336,0),
  (4096,6391321,0),
  (4097,111625512157184,0),
  (4098,2019204092580304257024,0),
  (4099,28944522263830427099239284736,0),
  (4100,548250961782457789713564781930086400,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok60 : j60.all run = true := by decide +kernel

end CubesEleven.Scan
