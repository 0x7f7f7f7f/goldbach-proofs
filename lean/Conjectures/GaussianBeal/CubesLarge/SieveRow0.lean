import Conjectures.GaussianBeal.CubesLarge.SieveDefs

namespace CubesLarge.Scan

def j0 : List Task := [
  (545,1559,0),
  (546,107990,0),
  (547,5875164,5767192),
  (548,425563546,0),
  (549,27252061593,0),
  (550,1742000719318,1443115040790)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok0 : j0.all run = true := by decide +kernel

end CubesLarge.Scan
