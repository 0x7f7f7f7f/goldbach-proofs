import Conjectures.GaussianBeal.CubesThirteen.SieveDefs

namespace CubesThirteen.Scan

def j51 : List Task := [
  (234,7809766631682060447510291594334757854380032,0),
  (235,2231345662329378559672639363206377107203882483712,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok51 : j51.all run = true := by decide +kernel

end CubesThirteen.Scan
