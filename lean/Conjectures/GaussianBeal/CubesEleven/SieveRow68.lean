import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j68 : List Task := [
  (4359,2489332852561681102561104606637913640771021116766479712256,0),
  (4360,175758848590827061387402103849814659650865952444992966361088,0),
  (4480,6649239,0),
  (4481,94034416631808,0),
  (4482,1726362311885141835776,0),
  (4483,32658644613141471581230333952,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok68 : j68.all run = true := by decide +kernel

end CubesEleven.Scan
