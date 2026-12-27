import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j24 : List Task := [
  (161,33876634602967214549870051328,0),
  (162,65681056422087124648172183900181757952,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok24 : j24.all run = true := by decide +kernel

end CubesThirteen.Scan
