import Mathlib
import Conjectures.TriangleLogSaving.Ph03.Batch0
import Conjectures.TriangleLogSaving.Ph03.Batch1
import Conjectures.TriangleLogSaving.Ph03.Batch2
import Conjectures.TriangleLogSaving.Ph03.Batch3
import Conjectures.TriangleLogSaving.Ph03.Batch4
import Conjectures.TriangleLogSaving.Ph03.Batch5
import Conjectures.TriangleLogSaving.Ph03.Batch6
import Conjectures.TriangleLogSaving.Ph03.Batch7
import Conjectures.TriangleLogSaving.Ph03.Batch8
import Conjectures.TriangleLogSaving.Ph03.Batch9
import Conjectures.TriangleLogSaving.Ph03.Batch10
import Conjectures.TriangleLogSaving.Ph03.Batch11
import Conjectures.TriangleLogSaving.Ph03.Batch12
import Conjectures.TriangleLogSaving.Ph03.Batch13
import Conjectures.TriangleLogSaving.Ph03.Batch14
import Conjectures.TriangleLogSaving.Ph03.Batch15
import Conjectures.TriangleLogSaving.Ph03.Batch16
import Conjectures.TriangleLogSaving.Ph03.Batch17
import Conjectures.TriangleLogSaving.Ph03.Batch18
import Conjectures.TriangleLogSaving.Ph03.Batch19
import Conjectures.TriangleLogSaving.Ph03.Batch20
import Conjectures.TriangleLogSaving.Ph03.Batch21
import Conjectures.TriangleLogSaving.Ph03.Batch22
import Conjectures.TriangleLogSaving.Ph03.Batch23

namespace F.SixProbe
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem checked (i : ℕ) (hi : i < 4777) : check i = true := by
  have e : List.range 4777 = List.range' 0 200 ++
      List.range' 200 200 ++
      List.range' 400 200 ++
      List.range' 600 200 ++
      List.range' 800 200 ++
      List.range' 1000 200 ++
      List.range' 1200 200 ++
      List.range' 1400 200 ++
      List.range' 1600 200 ++
      List.range' 1800 200 ++
      List.range' 2000 200 ++
      List.range' 2200 200 ++
      List.range' 2400 200 ++
      List.range' 2600 200 ++
      List.range' 2800 200 ++
      List.range' 3000 200 ++
      List.range' 3200 200 ++
      List.range' 3400 200 ++
      List.range' 3600 200 ++
      List.range' 3800 200 ++
      List.range' 4000 200 ++
      List.range' 4200 200 ++
      List.range' 4400 200 ++
      List.range' 4600 177 := by decide +kernel
  have b : (List.range 4777).all check = true := by
    rw [e]
    simp only [List.all_append,batch0,batch1,batch2,batch3,batch4,batch5,batch6,batch7,batch8,batch9,batch10,batch11,batch12,batch13,batch14,batch15,batch16,batch17,batch18,batch19,batch20,batch21,batch22,batch23,Bool.and_self]
  exact List.all_eq_true.mp b i (List.mem_range.mpr hi)

end F.SixProbe
