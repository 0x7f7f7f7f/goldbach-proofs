import Conjectures.TriangleLogSaving.Ph05.PH5Families3

namespace F.PH5Support.Batch
def part3_21 : List Family := [f3_21]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_21_pass : part3_21.all (familyOk 3) = true := by decide +kernel
def part3_22 : List Family := [f3_22]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_22_pass : part3_22.all (familyOk 3) = true := by decide +kernel
def part3_23 : List Family := [f3_23]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_23_pass : part3_23.all (familyOk 3) = true := by decide +kernel
def part3_24 : List Family := [f3_24]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_24_pass : part3_24.all (familyOk 3) = true := by decide +kernel
def part3_25 : List Family := [f3_25]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_25_pass : part3_25.all (familyOk 3) = true := by decide +kernel
def part3_26 : List Family := [f3_26]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_26_pass : part3_26.all (familyOk 3) = true := by decide +kernel
def part3_27 : List Family := [f3_27]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_27_pass : part3_27.all (familyOk 3) = true := by decide +kernel
def part3_28 : List Family := [f3_28]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_28_pass : part3_28.all (familyOk 3) = true := by decide +kernel
def part3_29 : List Family := [f3_29]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_29_pass : part3_29.all (familyOk 3) = true := by decide +kernel
def part3_30 : List Family := [f3_30]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_30_pass : part3_30.all (familyOk 3) = true := by decide +kernel
def part3_31 : List Family := [f3_31]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_31_pass : part3_31.all (familyOk 3) = true := by decide +kernel
def part3_32 : List Family := [f3_32]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_32_pass : part3_32.all (familyOk 3) = true := by decide +kernel
def part3_33 : List Family := [f3_33]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_33_pass : part3_33.all (familyOk 3) = true := by decide +kernel
def part3_34 : List Family := [f3_34]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_34_pass : part3_34.all (familyOk 3) = true := by decide +kernel
def part3_35 : List Family := [f3_35]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_35_pass : part3_35.all (familyOk 3) = true := by decide +kernel
def part3_36 : List Family := [f3_36]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_36_pass : part3_36.all (familyOk 3) = true := by decide +kernel
def part3_37 : List Family := [f3_37]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_37_pass : part3_37.all (familyOk 3) = true := by decide +kernel
def part3_38 : List Family := [f3_38]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_38_pass : part3_38.all (familyOk 3) = true := by decide +kernel
def part3_39 : List Family := [f3_39]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_39_pass : part3_39.all (familyOk 3) = true := by decide +kernel
def part3_40 : List Family := [f3_40]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_40_pass : part3_40.all (familyOk 3) = true := by decide +kernel
def sheet3_1 : List Family := part3_21 ++ part3_22 ++ part3_23 ++ part3_24 ++ part3_25 ++ part3_26 ++ part3_27 ++ part3_28 ++ part3_29 ++ part3_30 ++ part3_31 ++ part3_32 ++ part3_33 ++ part3_34 ++ part3_35 ++ part3_36 ++ part3_37 ++ part3_38 ++ part3_39 ++ part3_40
theorem sheet3_1_pass : sheet3_1.all (familyOk 3) = true := by
  simp only [sheet3_1,List.all_append,Bool.and_self,part3_21_pass,part3_22_pass,part3_23_pass,part3_24_pass,part3_25_pass,part3_26_pass,part3_27_pass,part3_28_pass,part3_29_pass,part3_30_pass,part3_31_pass,part3_32_pass,part3_33_pass,part3_34_pass,part3_35_pass,part3_36_pass,part3_37_pass,part3_38_pass,part3_39_pass,part3_40_pass]
end F.PH5Support.Batch
