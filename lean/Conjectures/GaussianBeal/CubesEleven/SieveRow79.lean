import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j79 : List Task := [
  (5252,486906576251725769723323539783680000,0),
  (5253,143635047996522224310112487126833754537984,0),
  (5376,6129183,0),
  (5377,107165188620288,0),
  (5378,2018105495746202566656,0),
  (5379,31439433479327152319248728064,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok79 : j79.all run = true := by decide +kernel

end CubesEleven.Scan
