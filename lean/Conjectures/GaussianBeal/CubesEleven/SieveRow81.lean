import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j81 : List Task := [
  (5632,6387159,0),
  (5633,107435788337152,0),
  (5634,1801302209684586889216,0),
  (5635,30201498162408254913994817536,0),
  (5760,6653594,0),
  (5761,102760817098752,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok81 : j81.all run = true := by decide +kernel

end CubesEleven.Scan
