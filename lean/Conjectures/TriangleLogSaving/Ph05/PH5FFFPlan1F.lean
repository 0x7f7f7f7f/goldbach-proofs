import Conjectures.TriangleLogSaving.Ph05.PH5FFFPlan1

namespace F.PH5Support.Batch.FFF

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block1_1_459 : Valid sheet1 1 459 477 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block1_1_477 : Valid sheet1 1 477 495 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block1_1_495 : Valid sheet1 1 495 513 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block1_1_513 : Valid sheet1 1 513 531 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block1_1_531 : Valid sheet1 1 531 549 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block1_1_549 : Valid sheet1 1 549 567 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block1_1_567 : Valid sheet1 1 567 585 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block1_1_585 : Valid sheet1 1 585 603 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block1_1_603 : Valid sheet1 1 603 621 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block1_1_621 : Valid sheet1 1 621 639 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block1_1_639 : Valid sheet1 1 639 657 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block1_1_657 : Valid sheet1 1 657 675 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block1_1_675 : Valid sheet1 1 675 693 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block1_1_693 : Valid sheet1 1 693 711 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block1_1_711 : Valid sheet1 1 711 729 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block1_1_729 : Valid sheet1 1 729 747 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block1_1_747 : Valid sheet1 1 747 765 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block1_1_765 : Valid sheet1 1 765 783 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block1_1_783 : Valid sheet1 1 783 801 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block1_1_801 : Valid sheet1 1 801 819 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block1_1_819 : Valid sheet1 1 819 837 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block1_1_837 : Valid sheet1 1 837 855 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block1_1_855 : Valid sheet1 1 855 873 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block1_1_873 : Valid sheet1 1 873 891 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block1_1_891 : Valid sheet1 1 891 909 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block1_1_909 : Valid sheet1 1 909 919 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block1_1 : Valid sheet1 1 459 919 :=
  (Valid.join (Valid.join (Valid.join (Valid.join block1_1_459 (Valid.join block1_1_477 block1_1_495)) (Valid.join block1_1_513 (Valid.join block1_1_531 block1_1_549))) (Valid.join (Valid.join block1_1_567 (Valid.join block1_1_585 block1_1_603)) (Valid.join (Valid.join block1_1_621 block1_1_639) (Valid.join block1_1_657 block1_1_675)))) (Valid.join (Valid.join (Valid.join block1_1_693 (Valid.join block1_1_711 block1_1_729)) (Valid.join block1_1_747 (Valid.join block1_1_765 block1_1_783))) (Valid.join (Valid.join block1_1_801 (Valid.join block1_1_819 block1_1_837)) (Valid.join (Valid.join block1_1_855 block1_1_873) (Valid.join block1_1_891 block1_1_909)))))

end F.PH5Support.Batch.FFF

namespace F.PH5Support.Batch.FFF
theorem valid1 : Valid sheet1 1 0 919 := (Valid.join block1_0 block1_1)
end F.PH5Support.Batch.FFF
