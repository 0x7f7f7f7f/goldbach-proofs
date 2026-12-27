import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

def j5 : List Task := [
  (491,521517211828154748884661204074177224364112733735629348879364761233174586196256),
  (614,11817456692226185766922),
  (615,360605007797911904)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok5 : j5.all run = true := by decide +kernel

end G4S.Scan
