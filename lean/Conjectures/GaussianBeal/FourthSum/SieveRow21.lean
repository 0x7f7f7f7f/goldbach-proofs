import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

def j21 : List Task := [
  (473,552571699329713892454949349404197103004783803479380605439414055278510400),
  (505,392388437068711217911087948294651795177728),
  (434,11004789400591)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok21 : j21.all run = true := by decide +kernel

end G4S.Scan
