import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

def j12 : List Task := [
  (476,18106667714831133515365478164818897647634313829819365578853036322438935225357),
  (446,8883469820625204400154617065484),
  (441,302563784879513478136192)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok12 : j12.all run = true := by decide +kernel

end G4S.Scan
