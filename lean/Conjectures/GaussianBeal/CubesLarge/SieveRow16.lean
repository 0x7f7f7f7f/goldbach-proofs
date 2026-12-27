import Conjectures.GaussianBeal.CubesLarge.SieveDefs

namespace CubesLarge.Scan

def j16 : List Task := [
  (571,113481177709772831335643715040918,28472738963140150741362802712)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok16 : j16.all run = true := by decide +kernel

end CubesLarge.Scan
