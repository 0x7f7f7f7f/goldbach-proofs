import Conjectures.GaussianBeal.CubesLarge.SieveDefs

namespace CubesLarge.Scan

def j24 : List Task := [
  (624,27686018043721071189506737814,0),
  (625,431697076259806161103848795,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok24 : j24.all run = true := by decide +kernel

end CubesLarge.Scan
