import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j45 : List Task := [
  (218,8147072837314584278205864144436473949585408,2211842848912834156326650960894966628352)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok45 : j45.all run = true := by decide +kernel

end CubesThirteen.Scan
