import Conjectures.OddPerfect.ZelinskyZ12First313.Branch
import Conjectures.OddPerfect.ZelinskyZ12First313.R17D313

namespace Conjectures.OddPerfect.ZelinskyZ12First313

namespace Z12Branch
open Z12Reduce

theorem noTail313 : NoTail 17 313 := by
  intro n x y u v _ _ _ _ _ _ _ _ ht
  exact Z12Row17D313.noTail ht

theorem solved313 : Solved 17 313 :=
  of_noTail (by decide) (by decide) noTail313

end Z12Branch

end Conjectures.OddPerfect.ZelinskyZ12First313
