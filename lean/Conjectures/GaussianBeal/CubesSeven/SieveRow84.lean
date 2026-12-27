import Conjectures.GaussianBeal.CubesSeven.SieveDefs

namespace CubesSeven.Scan

def j84 : List Task := [
  (6789,7787561351185044473740263462135057570856960,0),
  (6912,5604757,41737939400249458811666009326430518680273032507629861982598714966)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok84 : j84.all run = true := by decide +kernel

end CubesSeven.Scan
