import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

def j30 : List Task := [
  (472,13818670842091299511718267591828189846776629286359664636966322000898056),
  (462,10739454575274006101714343831601819179854589611980367881),
  (600,10492937),
  (939,262496),
  (1447,256)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok30 : j30.all run = true := by decide +kernel

end G4S.Scan
