import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j76 : List Task := [
  (4992,6125083,0),
  (4993,98501199396864,0),
  (4994,1872837949115693268992,0),
  (4995,30143474445433235583254134784,0),
  (4996,527146718449045655315759699247235072,0),
  (4997,9192252278746661590580565456841637869125632,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok76 : j76.all run = true := by decide +kernel

end CubesEleven.Scan
