import Conjectures.GaussianBeal.QuarticSevenLow.Zero

namespace GQ7L.AtZero

set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok6_0 : row base6 0 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok6_1 : row base6 1 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok6_2 : row base6 2 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok6_3 : row base6 3 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok6_4 : row base6 4 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok6_5 : row base6 5 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok6_6 : row base6 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok6_7 : row base6 7 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok6_8 : row base6 8 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok6_9 : row base6 9 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok6_10 : row base6 10 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok6_11 : row base6 11 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok6_12 : row base6 12 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok6_13 : row base6 13 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok6_14 : row base6 14 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok6_15 : row base6 15 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok6_16 : row base6 16 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok6_17 : row base6 17 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok6_18 : row base6 18 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok6_19 : row base6 19 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok6_20 : row base6 20 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok6_21 : row base6 21 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok6_22 : row base6 22 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok6_23 : row base6 23 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok6_24 : row base6 24 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok6_25 : row base6 25 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok6_26 : row base6 26 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok6_27 : row base6 27 = true := by decide +kernel

set_option maxHeartbeats 1800000 in
theorem pass6 : pass base6 = true := by
  simp only [pass,show List.range 28 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] by decide,
    List.all_cons,List.all_nil,Bool.and_true,
    ok6_0, ok6_1, ok6_2, ok6_3, ok6_4, ok6_5, ok6_6, ok6_7, ok6_8, ok6_9, ok6_10, ok6_11, ok6_12, ok6_13, ok6_14, ok6_15, ok6_16, ok6_17, ok6_18, ok6_19, ok6_20, ok6_21, ok6_22, ok6_23, ok6_24, ok6_25, ok6_26, ok6_27]

end GQ7L.AtZero
