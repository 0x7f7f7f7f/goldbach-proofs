import Conjectures.GaussianBeal.CubesSeven.SieveDefs

namespace CubesSeven.Scan

def j24 : List Task := [
  (3333,7804148787344444438918230070440295990820864,0),
  (3334,1952965460016120790996848992008907610524728950784,0),
  (3456,6120856,36802247837194893497088135405627278380153366122650359711395337689)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok24 : j24.all run = true := by decide +kernel

end CubesSeven.Scan
