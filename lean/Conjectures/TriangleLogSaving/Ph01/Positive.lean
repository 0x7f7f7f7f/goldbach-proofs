import Conjectures.TriangleLogSaving.Ph01.Guard00
import Conjectures.TriangleLogSaving.Ph01.Guard01
import Conjectures.TriangleLogSaving.Ph01.Guard02
import Conjectures.TriangleLogSaving.Ph01.Guard03
import Conjectures.TriangleLogSaving.Ph01.Guard04
import Conjectures.TriangleLogSaving.Ph01.Guard05
import Conjectures.TriangleLogSaving.Ph01.Guard06
import Conjectures.TriangleLogSaving.Ph01.Guard07
import Conjectures.TriangleLogSaving.Ph01.Guard08
import Conjectures.TriangleLogSaving.Ph01.Guard09
import Conjectures.TriangleLogSaving.Ph01.Guard10
import Conjectures.TriangleLogSaving.Ph01.Guard11
import Conjectures.TriangleLogSaving.Ph01.Guard12
import Conjectures.TriangleLogSaving.Ph01.Guard13
import Conjectures.TriangleLogSaving.Ph01.Guard14
import Conjectures.TriangleLogSaving.Ph01.Guard15
import Conjectures.TriangleLogSaving.Ph01.Guard16
import Conjectures.TriangleLogSaving.Ph01.Guard17
import Conjectures.TriangleLogSaving.Ph01.Guard18
import Conjectures.TriangleLogSaving.Ph01.Guard19
import Conjectures.TriangleLogSaving.Ph01.Guard20
import Conjectures.TriangleLogSaving.Ph01.Guard21
import Conjectures.TriangleLogSaving.Ph01.Guard22
import Conjectures.TriangleLogSaving.Ph01.Guard23
import Conjectures.TriangleLogSaving.Ph01.Guard24
import Conjectures.TriangleLogSaving.Ph01.Guard25
import Conjectures.TriangleLogSaving.Ph01.Guard26
import Conjectures.TriangleLogSaving.Ph01.Guard27
import Conjectures.TriangleLogSaving.Ph01.Guard28
import Conjectures.TriangleLogSaving.Ph01.Guard29
import Conjectures.TriangleLogSaving.Ph01.Guard30
import Conjectures.TriangleLogSaving.Ph01.Guard31
import Conjectures.TriangleLogSaving.Ph01.Guard32
import Conjectures.TriangleLogSaving.Ph01.Guard33
import Conjectures.TriangleLogSaving.Ph01.Guard34
import Conjectures.TriangleLogSaving.Ph01.Guard35
import Conjectures.TriangleLogSaving.Ph01.Guard36
import Conjectures.TriangleLogSaving.Ph01.Guard37
import Conjectures.TriangleLogSaving.Ph01.Guard38
import Conjectures.TriangleLogSaving.Ph01.Guard39
import Conjectures.TriangleLogSaving.Ph01.Guard40
import Conjectures.TriangleLogSaving.Ph01.Guard41
import Conjectures.TriangleLogSaving.Ph01.Guard42
import Conjectures.TriangleLogSaving.Ph01.Guard43
import Conjectures.TriangleLogSaving.Ph01.Guard44
import Conjectures.TriangleLogSaving.Ph01.Guard45
import Conjectures.TriangleLogSaving.Ph01.Guard46
import Conjectures.TriangleLogSaving.Ph01.Guard47
import Conjectures.TriangleLogSaving.Ph01.Guard48
import Conjectures.TriangleLogSaving.Ph01.Guard49
import Conjectures.TriangleLogSaving.Ph01.Guard50
import Conjectures.TriangleLogSaving.Ph01.Guard51
import Conjectures.TriangleLogSaving.Ph01.Guard52
import Conjectures.TriangleLogSaving.Ph01.Guard53
import Conjectures.TriangleLogSaving.Ph01.Guard54
import Conjectures.TriangleLogSaving.Ph01.Guard55
import Conjectures.TriangleLogSaving.Ph01.Guard56
import Conjectures.TriangleLogSaving.Ph01.Guard57
import Conjectures.TriangleLogSaving.Ph01.Guard58
import Conjectures.TriangleLogSaving.Ph01.Guard59
import Conjectures.TriangleLogSaving.Ph01.Guard60
import Conjectures.TriangleLogSaving.Ph01.Guard61
import Conjectures.TriangleLogSaving.Ph01.Guard62
import Conjectures.TriangleLogSaving.Ph01.Guard63

namespace F.PH1
open Finset

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem positive : ∀ S ∈ goodSets, safe pos (B ∪ F.PH1.add S) := by
  simp only [goodSets, Finset.forall_mem_insert]
  exact ⟨Guard00.guard,
    Guard01.guard,
    Guard02.guard,
    Guard03.guard,
    Guard04.guard,
    Guard05.guard,
    Guard06.guard,
    Guard07.guard,
    Guard08.guard,
    Guard09.guard,
    Guard10.guard,
    Guard11.guard,
    Guard12.guard,
    Guard13.guard,
    Guard14.guard,
    Guard15.guard,
    Guard16.guard,
    Guard17.guard,
    Guard18.guard,
    Guard19.guard,
    Guard20.guard,
    Guard21.guard,
    Guard22.guard,
    Guard23.guard,
    Guard24.guard,
    Guard25.guard,
    Guard26.guard,
    Guard27.guard,
    Guard28.guard,
    Guard29.guard,
    Guard30.guard,
    Guard31.guard,
    Guard32.guard,
    Guard33.guard,
    Guard34.guard,
    Guard35.guard,
    Guard36.guard,
    Guard37.guard,
    Guard38.guard,
    Guard39.guard,
    Guard40.guard,
    Guard41.guard,
    Guard42.guard,
    Guard43.guard,
    Guard44.guard,
    Guard45.guard,
    Guard46.guard,
    Guard47.guard,
    Guard48.guard,
    Guard49.guard,
    Guard50.guard,
    Guard51.guard,
    Guard52.guard,
    Guard53.guard,
    Guard54.guard,
    Guard55.guard,
    Guard56.guard,
    Guard57.guard,
    Guard58.guard,
    Guard59.guard,
    Guard60.guard,
    Guard61.guard,
    Guard62.guard,
    by intro S hs; rw [Finset.mem_singleton.mp hs]; exact Guard63.guard⟩

end F.PH1
