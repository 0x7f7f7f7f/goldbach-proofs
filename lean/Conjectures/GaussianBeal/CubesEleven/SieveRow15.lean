import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j15 : List Task := [
  (1921,103036651307008,195599115166965234369608098640503988246748846635365617271248760187020101922748662961612342651363864807739205091328)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok15 : j15.all run = true := by decide +kernel

end CubesEleven.Scan
