import Conjectures.GaussianBeal.QuarticSevenLow.Zero

namespace GQ7L.AtZero

set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok0_0 : row base0 0 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok0_1 : row base0 1 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok0_2 : row base0 2 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok0_3 : row base0 3 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok0_4 : row base0 4 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok0_5 : row base0 5 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok0_6 : row base0 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok0_7 : row base0 7 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok0_8 : row base0 8 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok0_9 : row base0 9 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok0_10 : row base0 10 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok0_11 : row base0 11 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok0_12 : row base0 12 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok0_13 : row base0 13 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok0_14 : row base0 14 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok0_15 : row base0 15 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok0_16 : row base0 16 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok0_17 : row base0 17 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok0_18 : row base0 18 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok0_19 : row base0 19 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok0_20 : row base0 20 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok0_21 : row base0 21 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok0_22 : row base0 22 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok0_23 : row base0 23 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok0_24 : row base0 24 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok0_25 : row base0 25 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok0_26 : row base0 26 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok0_27 : row base0 27 = true := by decide +kernel

set_option maxHeartbeats 1800000 in
theorem pass0 : pass base0 = true := by
  simp only [pass,show List.range 28 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] by decide,
    List.all_cons,List.all_nil,Bool.and_true,
    ok0_0, ok0_1, ok0_2, ok0_3, ok0_4, ok0_5, ok0_6, ok0_7, ok0_8, ok0_9, ok0_10, ok0_11, ok0_12, ok0_13, ok0_14, ok0_15, ok0_16, ok0_17, ok0_18, ok0_19, ok0_20, ok0_21, ok0_22, ok0_23, ok0_24, ok0_25, ok0_26, ok0_27]

end GQ7L.AtZero
