import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j35 : List Task := [
  (3073,129286434455552,205223552203653648902285869251152725308587606224474015203569879762298939582158816463515852805024024933792510640128)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok35 : j35.all run = true := by decide +kernel

end CubesEleven.Scan
