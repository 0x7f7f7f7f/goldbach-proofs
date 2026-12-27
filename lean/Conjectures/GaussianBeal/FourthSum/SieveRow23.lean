import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

def j23 : List Task := [
  (471,539515333468666360966068446150684523660296294758442904559255722262848),
  (458,16089375794943138577290282525922669492764004066313),
  (605,387475071861088)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok23 : j23.all run = true := by decide +kernel

end G4S.Scan
