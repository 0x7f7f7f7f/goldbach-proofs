import Conjectures.GaussianBeal.CubesLarge.SieveDefs

namespace CubesLarge.Scan

def j3 : List Task := [
  (556,101111618851939641550230,127504309370089253634075),
  (557,7066534215301160923391337,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok3 : j3.all run = true := by decide +kernel

end CubesLarge.Scan
