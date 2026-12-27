import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j19 : List Task := [
  (2177,102830492876800,0),
  (2178,2024951248654782431232,0),
  (2179,29002550703171929299625181184,0),
  (2180,138966197050019648139076088889344,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok19 : j19.all run = true := by decide +kernel

end CubesEleven.Scan
