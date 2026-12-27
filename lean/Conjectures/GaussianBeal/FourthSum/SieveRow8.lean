import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

def j8 : List Task := [
  (481,607558834791917743862423223109727232032286011514399199243542627133566218874525122880),
  (447,365440286793686144026922411360544),
  (436,7891204626719754)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok8 : j8.all run = true := by decide +kernel

end G4S.Scan
