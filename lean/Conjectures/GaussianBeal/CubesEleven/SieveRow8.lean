import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j8 : List Task := [
  (1280,6391386,0),
  (1281,111762967887872,0),
  (1282,31586277461539684352,0),
  (1408,6391321,0),
  (1409,107296218677248,0),
  (1410,1656034944529054302208,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok8 : j8.all run = true := by decide +kernel

end CubesEleven.Scan
