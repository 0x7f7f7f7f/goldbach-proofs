import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j42 : List Task := [
  (3333,8844057017566815522925794485980020766408704,0),
  (3334,2316980523891736152536136521373346815386847281152,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok42 : j42.all run = true := by decide +kernel

end CubesEleven.Scan
