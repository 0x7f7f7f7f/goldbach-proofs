import Conjectures.OddPerfect.ZelinskyZ12Tail269Part5279.Run

namespace Conjectures.OddPerfect.ZelinskyZ12Tail269Part5279

open Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374 Conjectures.OddPerfect.ZelinskyZ12Tail353Middle
namespace HalfFast

set_option maxHeartbeats 4000000 in
theorem table : ∀ i j : Fin 64, nonSquare i.val (j.val*j.val) = false := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem primorial_mod : Z12Fast.intervalProduct 13 0 % primorial = 0 := by
  decide +kernel
end HalfFast

end Conjectures.OddPerfect.ZelinskyZ12Tail269Part5279
