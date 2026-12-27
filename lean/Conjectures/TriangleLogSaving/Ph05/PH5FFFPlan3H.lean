import Conjectures.TriangleLogSaving.Ph05.PH5FFFPlan3D

namespace F.PH5Support.Batch.FFF

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_2_840 : Valid sheet3 3 840 858 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_2_858 : Valid sheet3 3 858 876 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_2_876 : Valid sheet3 3 876 894 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_2_894 : Valid sheet3 3 894 912 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_2_912 : Valid sheet3 3 912 930 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_2_930 : Valid sheet3 3 930 948 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_2_948 : Valid sheet3 3 948 966 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_2_966 : Valid sheet3 3 966 984 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_2_984 : Valid sheet3 3 984 1002 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_2_1002 : Valid sheet3 3 1002 1020 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_2_1020 : Valid sheet3 3 1020 1038 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_2_1038 : Valid sheet3 3 1038 1056 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_2_1056 : Valid sheet3 3 1056 1074 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_2_1074 : Valid sheet3 3 1074 1092 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_2_1092 : Valid sheet3 3 1092 1110 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_2_1110 : Valid sheet3 3 1110 1128 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_2_1128 : Valid sheet3 3 1128 1146 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_2_1146 : Valid sheet3 3 1146 1164 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_2_1164 : Valid sheet3 3 1164 1182 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_2_1182 : Valid sheet3 3 1182 1200 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_2_1200 : Valid sheet3 3 1200 1218 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_2_1218 : Valid sheet3 3 1218 1236 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_2_1236 : Valid sheet3 3 1236 1254 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_2_1254 : Valid sheet3 3 1254 1260 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block3_2 : Valid sheet3 3 840 1260 :=
  (Valid.join (Valid.join (Valid.join (Valid.join block3_2_840 (Valid.join block3_2_858 block3_2_876)) (Valid.join block3_2_894 (Valid.join block3_2_912 block3_2_930))) (Valid.join (Valid.join block3_2_948 (Valid.join block3_2_966 block3_2_984)) (Valid.join block3_2_1002 (Valid.join block3_2_1020 block3_2_1038)))) (Valid.join (Valid.join (Valid.join block3_2_1056 (Valid.join block3_2_1074 block3_2_1092)) (Valid.join block3_2_1110 (Valid.join block3_2_1128 block3_2_1146))) (Valid.join (Valid.join block3_2_1164 (Valid.join block3_2_1182 block3_2_1200)) (Valid.join block3_2_1218 (Valid.join block3_2_1236 block3_2_1254)))))

end F.PH5Support.Batch.FFF

namespace F.PH5Support.Batch.FFF
theorem valid3 : Valid sheet3 3 0 1260 := (Valid.join block3_0 (Valid.join block3_1 block3_2))
end F.PH5Support.Batch.FFF
