import Conjectures.TriangleLogSaving.Ph05.PH5FFFPlan3

namespace F.PH5Support.Batch.FFF

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_1_420 : Valid sheet3 3 420 438 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_1_438 : Valid sheet3 3 438 456 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_1_456 : Valid sheet3 3 456 474 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_1_474 : Valid sheet3 3 474 492 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_1_492 : Valid sheet3 3 492 510 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_1_510 : Valid sheet3 3 510 528 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_1_528 : Valid sheet3 3 528 546 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_1_546 : Valid sheet3 3 546 564 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_1_564 : Valid sheet3 3 564 582 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_1_582 : Valid sheet3 3 582 600 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_1_600 : Valid sheet3 3 600 618 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_1_618 : Valid sheet3 3 618 636 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_1_636 : Valid sheet3 3 636 654 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_1_654 : Valid sheet3 3 654 672 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_1_672 : Valid sheet3 3 672 690 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_1_690 : Valid sheet3 3 690 708 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_1_708 : Valid sheet3 3 708 726 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_1_726 : Valid sheet3 3 726 744 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_1_744 : Valid sheet3 3 744 762 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_1_762 : Valid sheet3 3 762 780 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_1_780 : Valid sheet3 3 780 798 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_1_798 : Valid sheet3 3 798 816 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_1_816 : Valid sheet3 3 816 834 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_1_834 : Valid sheet3 3 834 840 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_1 : Valid sheet3 3 420 840 :=
  (Valid.join (Valid.join (Valid.join (Valid.join block3_1_420 (Valid.join block3_1_438 block3_1_456)) (Valid.join block3_1_474 (Valid.join block3_1_492 block3_1_510))) (Valid.join (Valid.join block3_1_528 (Valid.join block3_1_546 block3_1_564)) (Valid.join block3_1_582 (Valid.join block3_1_600 block3_1_618)))) (Valid.join (Valid.join (Valid.join block3_1_636 (Valid.join block3_1_654 block3_1_672)) (Valid.join block3_1_690 (Valid.join block3_1_708 block3_1_726))) (Valid.join (Valid.join block3_1_744 (Valid.join block3_1_762 block3_1_780)) (Valid.join block3_1_798 (Valid.join block3_1_816 block3_1_834)))))

end F.PH5Support.Batch.FFF
