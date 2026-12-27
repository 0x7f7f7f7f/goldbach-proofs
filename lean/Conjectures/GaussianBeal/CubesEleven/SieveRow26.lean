import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j26 : List Task := [
  (2564,507340866242917284882437614822490112,0),
  (2565,38547611877762560314210404748129992704,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok26 : j26.all run = true := by decide +kernel

end CubesEleven.Scan
