import Conjectures.GaussianBeal.CubesLarge.SieveDefs

namespace CubesLarge.Scan

def j13 : List Task := [
  (568,1814965528129559428255652671234731513303,1956632371823579746082248391418770358294)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok13 : j13.all run = true := by decide +kernel

end CubesLarge.Scan
