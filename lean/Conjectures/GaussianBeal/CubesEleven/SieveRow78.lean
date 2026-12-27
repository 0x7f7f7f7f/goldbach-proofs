import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j78 : List Task := [
  (5125,9192508819749848079344035891604271975628800,0),
  (5126,535217884764734955396857238543560676143529984,0),
  (5248,6649369,0),
  (5249,111765081817088,0),
  (5250,1798978915226817134592,0),
  (5251,28924877219261689375150309376,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok78 : j78.all run = true := by decide +kernel

end CubesEleven.Scan
