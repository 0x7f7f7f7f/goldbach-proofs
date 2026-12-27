import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j69 : List Task := [
  (4484,527466324856628197653612055542890496,0),
  (4485,8163323471769473911683186487619828739735552,0),
  (4486,136775175759825201688521424202707929920455653195776,0),
  (4487,35855382121045099356214714514867084959407867748100866048,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok69 : j69.all run = true := by decide +kernel

end CubesEleven.Scan
