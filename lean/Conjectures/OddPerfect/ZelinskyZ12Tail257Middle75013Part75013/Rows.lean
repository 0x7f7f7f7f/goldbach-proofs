import Conjectures.OddPerfect.ZelinskyZ12Tail257Middle75013Part75013.Grid
import Conjectures.OddPerfect.ZelinskyZ12Tail257Middle75013Part75013.Leaf0
import Conjectures.OddPerfect.ZelinskyZ12Tail257Middle75013Part75013.Leaf1

namespace Conjectures.OddPerfect.ZelinskyZ12Tail257Middle75013Part75013

open Conjectures.OddPerfect.ZelinskyZ12Tail257Middle75013Part75013.Z12Delta
def row75013 : Index := (75013,[(518729, 518984), (548397, 564454), (567639, 569883), (571920, 577083), (1019010, 1048005)])
theorem solved75013 : Block [row75013] := .more (.more leaf75013y518729 (.more (HalfFast.Ys.join leaf75013y548397 leaf75013y562797) (.more leaf75013y567639 (.more leaf75013y571920 (.more (HalfFast.Ys.join leaf75013y1019010 (HalfFast.Ys.join leaf75013y1033410 leaf75013y1047810)) .nil))))) .nil
set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem checked : Block [row75013] :=
  solved75013

end Conjectures.OddPerfect.ZelinskyZ12Tail257Middle75013Part75013
