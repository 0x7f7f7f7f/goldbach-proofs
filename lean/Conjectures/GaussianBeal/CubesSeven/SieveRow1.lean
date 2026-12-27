import Conjectures.GaussianBeal.CubesSeven.SieveDefs

namespace CubesSeven.Scan

def j1 : List Task := [
  (640,6125078,0),
  (641,25098715136,0),
  (768,6907289,45003664260288459405703144499664571823516337540941316656834639578)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok1 : j1.all run = true := by decide +kernel

end CubesSeven.Scan
