import Conjectures.TriangleLogSaving.Rt02.SingleSound
import Conjectures.TriangleLogSaving.Rt02.SingleCert
import Conjectures.TriangleLogSaving.Rt02.SingleTests

namespace RTTwoSingle
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Keep row 11 even when the length bound on 132 is removed. -/
theorem obstruction : ¬ RTTwoPos.Relax 132 (RQTenData.pick 9221) := by
  rintro ⟨g,ht,hs⟩
  obtain ⟨σ,hp,hc,hl,cost⟩ := RQTenData.lower true ht hs
  refine RQTenRefine.root exhausted (consistent hp hc ?_)
  intro r hr
  refine woven_of true hp hc hl hr (all_checked r hr) ?_
  intro i hi
  obtain ⟨h1,h2⟩ := required r (mem_range.mpr hr) i hi
  exact cost i h1 h2

end RTTwoSingle
