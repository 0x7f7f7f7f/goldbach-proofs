import Conjectures.OddPerfect.ZelinskyZ12First397.Exception719
import Conjectures.OddPerfect.ZelinskyZ12First397.Regular397

namespace Conjectures.OddPerfect.ZelinskyZ12First397

namespace Z12Branch
open Z12Reduce

theorem noTail397 : NoTail 17 397 := by
  intro n x y u v hn ho hk hp hb hl hs hr ht
  obtain ⟨hlo,hhi⟩ := fifth_bounds ht
  rcases hlo.eq_or_lt with he|hx
  · subst x
    exact no719 hn ho hk hp hb hl hs hr ht
  · exact Z12Reg397.excludeTail hx hhi ht

theorem solved397 : Solved 17 397 :=
  of_noTail (by decide) (by decide) noTail397

end Z12Branch

end Conjectures.OddPerfect.ZelinskyZ12First397
