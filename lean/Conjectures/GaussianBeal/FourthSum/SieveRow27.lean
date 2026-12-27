import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

def j27 : List Task := [
  (496,15181436308549043099823136343124614922729520871412205101396765189131),
  (504,11162636069746586596641753740934954306514953),
  (601,335839552),
  (1110,9225),
  (2467,0),
  (2637,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok27 : j27.all run = true := by decide +kernel

end G4S.Scan
