import Conjectures.GaussianBeal.CubesLarge.SieveDefs

namespace CubesLarge.Scan

def j9 : List Task := [
  (564,29749074016761742079365912419156723285,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok9 : j9.all run = true := by decide +kernel

end CubesLarge.Scan
