import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.AlphabetList
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Subeigen

/-! Kernel calculation of the number of ordered normal pairs, using the
verified alphabet and decidable standard relation from Goldbach Proofs
AdjointCyclicCartanGrowth by @blhqqqqq (Apache 2.0). -/

noncomputable section
open ACG
namespace ABEG.Degree

def rowCount (a : Letter) := (alphabetList.filter (fun b => !Subeig.checkStd a b)).length

set_option maxHeartbeats 50000000 in
theorem ordered_size : (alphabetList.map rowCount).sum = 34504 := by
  decide +kernel

end ABEG.Degree
