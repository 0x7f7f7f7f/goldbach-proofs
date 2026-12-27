import Conjectures.TriangleLogSaving.Ph05.PH5FFFPlan2D

namespace F.PH5Support.Batch.FFF

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block2_2_836 : Valid sheet2 2 836 854 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block2_2_854 : Valid sheet2 2 854 872 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block2_2_872 : Valid sheet2 2 872 890 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block2_2_890 : Valid sheet2 2 890 908 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block2_2_908 : Valid sheet2 2 908 926 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block2_2_926 : Valid sheet2 2 926 944 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block2_2_944 : Valid sheet2 2 944 962 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block2_2_962 : Valid sheet2 2 962 980 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block2_2_980 : Valid sheet2 2 980 998 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block2_2_998 : Valid sheet2 2 998 1016 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block2_2_1016 : Valid sheet2 2 1016 1034 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block2_2_1034 : Valid sheet2 2 1034 1052 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block2_2_1052 : Valid sheet2 2 1052 1070 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block2_2_1070 : Valid sheet2 2 1070 1088 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block2_2_1088 : Valid sheet2 2 1088 1106 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block2_2_1106 : Valid sheet2 2 1106 1124 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block2_2_1124 : Valid sheet2 2 1124 1142 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block2_2_1142 : Valid sheet2 2 1142 1160 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block2_2_1160 : Valid sheet2 2 1160 1178 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block2_2_1178 : Valid sheet2 2 1178 1196 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block2_2_1196 : Valid sheet2 2 1196 1214 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block2_2_1214 : Valid sheet2 2 1214 1232 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block2_2_1232 : Valid sheet2 2 1232 1250 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block2_2_1250 : Valid sheet2 2 1250 1254 := by
  apply Valid.range
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem block2_2 : Valid sheet2 2 836 1254 :=
  (Valid.join (Valid.join (Valid.join (Valid.join block2_2_836 (Valid.join block2_2_854 block2_2_872)) (Valid.join block2_2_890 (Valid.join block2_2_908 block2_2_926))) (Valid.join (Valid.join block2_2_944 (Valid.join block2_2_962 block2_2_980)) (Valid.join block2_2_998 (Valid.join block2_2_1016 block2_2_1034)))) (Valid.join (Valid.join (Valid.join block2_2_1052 (Valid.join block2_2_1070 block2_2_1088)) (Valid.join block2_2_1106 (Valid.join block2_2_1124 block2_2_1142))) (Valid.join (Valid.join block2_2_1160 (Valid.join block2_2_1178 block2_2_1196)) (Valid.join block2_2_1214 (Valid.join block2_2_1232 block2_2_1250)))))

end F.PH5Support.Batch.FFF

namespace F.PH5Support.Batch.FFF
theorem valid2 : Valid sheet2 2 0 1254 := (Valid.join block2_0 (Valid.join block2_1 block2_2))
end F.PH5Support.Batch.FFF
