import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

def j4 : List Task := [
  (482,17501110960511417167185886971913011726439987690801998022544921882797941576086990105613),
  (508,9453965359278727373835),
  (617,352153294373248)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok4 : j4.all run = true := by decide +kernel

end G4S.Scan
