import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j54 : List Task := [
  (242,8158217167902844918878104537374225269260288,2041702639008025899875144006647144251392),
  (243,34811463254906302723937256223604092310835429376,557518629963265578538392956816209037649510400)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok54 : j54.all run = true := by decide +kernel

end CubesThirteen.Scan
