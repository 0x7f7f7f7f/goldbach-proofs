import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j52 : List Task := [
  (3718,142534075598403352747345325018000097499037023862784,0),
  (3719,583291149465312678266763431476399418276761301631893504,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok52 : j52.all run = true := by decide +kernel

end CubesEleven.Scan
