import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j4 : List Task := [
  (769,1815009558528,214847843549563871048816681272531463594571372702803358690554325546581561297039160477259748506528084058498601582592),
  (896,6120923,0),
  (897,107379970539520,0),
  (1024,7435802,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok4 : j4.all run = true := by decide +kernel

end CubesEleven.Scan
