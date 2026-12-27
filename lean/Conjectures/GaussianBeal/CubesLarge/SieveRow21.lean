import Conjectures.GaussianBeal.CubesLarge.SieveDefs

namespace CubesLarge.Scan

def j21 : List Task := [
  (619,2019187302239275955739,0),
  (620,110262356257930926454168,103892458941548676775968)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok21 : j21.all run = true := by decide +kernel

end CubesLarge.Scan
