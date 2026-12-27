import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j36 : List Task := [
  (194,8146987745340440631590281813688600515051520,2126772906219706857314260875349065728000),
  (195,557518629963265578538392956816209037649510400,735924591551510563670678702997395929697353728)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok36 : j36.all run = true := by decide +kernel

end CubesThirteen.Scan
