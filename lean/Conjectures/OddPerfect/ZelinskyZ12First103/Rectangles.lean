import Conjectures.OddPerfect.ZelinskyZ12First103.Half103
import Conjectures.OddPerfect.ZelinskyZ12First103.Div103
import Conjectures.OddPerfect.ZelinskyZ12First103.Direct103
import Conjectures.OddPerfect.ZelinskyZ12First103.FifthBranch

namespace Conjectures.OddPerfect.ZelinskyZ12First103
open Conjectures.OddPerfect.ZelinskyZ12First313

namespace Z12Gen.Example103
open Z12Reduce

theorem all_closed : ClosedAll := by
  unfold ClosedAll
  simp only [boxes,List.forall_mem_cons]
  exact ⟨close0, close1, close2, close3, close4, close5, close6, close7, close8, close9, close10, close11, close12, close13, close14, close15, close16, close17, close18, close19, close20, close21, close22, close23, close24, close25, close26, close27, close28, close29, close30, close31, close32, close33, close34, close35, close36,by simp⟩

/-- The first five primes alone suffice, with no numerical or classification
assumptions beyond the registered assumptions on the primitive number. -/
theorem solved1399 : Target1399 := solve1399_of_closed all_closed

end Z12Gen.Example103

end Conjectures.OddPerfect.ZelinskyZ12First103
