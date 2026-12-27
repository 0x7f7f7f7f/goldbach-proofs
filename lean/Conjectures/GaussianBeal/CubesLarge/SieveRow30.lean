import Conjectures.GaussianBeal.CubesLarge.SieveDefs

namespace CubesLarge.Scan

def j30 : List Task := [
  (933,25171760599,0),
  (934,375739991,8126495),
  (935,6387160,0),
  (993,1621,0),
  (994,104089,0),
  (995,6911907,5505049),
  (996,426628507,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok30 : j30.all run = true := by decide +kernel

end CubesLarge.Scan
