import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

def j9 : List Task := [
  (487,622261604289129065607117452714651354048851815950761172705495146908689106478098783961376),
  (442,10889787497062045620119567),
  (437,324611360757678336)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok9 : j9.all run = true := by decide +kernel

end G4S.Scan
