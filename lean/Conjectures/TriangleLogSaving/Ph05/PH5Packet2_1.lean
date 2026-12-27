import Conjectures.TriangleLogSaving.Ph05.PH5Families2

namespace F.PH5Support.Batch
def part2_21 : List Family := [f2_21]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_21_pass : part2_21.all (familyOk 2) = true := by decide +kernel
def part2_22 : List Family := [f2_22]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_22_pass : part2_22.all (familyOk 2) = true := by decide +kernel
def part2_23 : List Family := [f2_23]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_23_pass : part2_23.all (familyOk 2) = true := by decide +kernel
def part2_24 : List Family := [f2_24]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_24_pass : part2_24.all (familyOk 2) = true := by decide +kernel
def part2_25 : List Family := [f2_25]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_25_pass : part2_25.all (familyOk 2) = true := by decide +kernel
def part2_26 : List Family := [f2_26]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_26_pass : part2_26.all (familyOk 2) = true := by decide +kernel
def part2_27 : List Family := [f2_27]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_27_pass : part2_27.all (familyOk 2) = true := by decide +kernel
def part2_28 : List Family := [f2_28]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_28_pass : part2_28.all (familyOk 2) = true := by decide +kernel
def part2_29 : List Family := [f2_29]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_29_pass : part2_29.all (familyOk 2) = true := by decide +kernel
def part2_30 : List Family := [f2_30]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_30_pass : part2_30.all (familyOk 2) = true := by decide +kernel
def part2_31 : List Family := [f2_31]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_31_pass : part2_31.all (familyOk 2) = true := by decide +kernel
def part2_32 : List Family := [f2_32]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_32_pass : part2_32.all (familyOk 2) = true := by decide +kernel
def part2_33 : List Family := [f2_33]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_33_pass : part2_33.all (familyOk 2) = true := by decide +kernel
def part2_34 : List Family := [f2_34]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_34_pass : part2_34.all (familyOk 2) = true := by decide +kernel
def part2_35 : List Family := [f2_35]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_35_pass : part2_35.all (familyOk 2) = true := by decide +kernel
def part2_36 : List Family := [f2_36]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_36_pass : part2_36.all (familyOk 2) = true := by decide +kernel
def part2_37 : List Family := [f2_37]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_37_pass : part2_37.all (familyOk 2) = true := by decide +kernel
def part2_38 : List Family := [f2_38]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_38_pass : part2_38.all (familyOk 2) = true := by decide +kernel
def part2_39 : List Family := [f2_39]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_39_pass : part2_39.all (familyOk 2) = true := by decide +kernel
def sheet2_1 : List Family := part2_21 ++ part2_22 ++ part2_23 ++ part2_24 ++ part2_25 ++ part2_26 ++ part2_27 ++ part2_28 ++ part2_29 ++ part2_30 ++ part2_31 ++ part2_32 ++ part2_33 ++ part2_34 ++ part2_35 ++ part2_36 ++ part2_37 ++ part2_38 ++ part2_39
theorem sheet2_1_pass : sheet2_1.all (familyOk 2) = true := by
  simp only [sheet2_1,List.all_append,Bool.and_self,part2_21_pass,part2_22_pass,part2_23_pass,part2_24_pass,part2_25_pass,part2_26_pass,part2_27_pass,part2_28_pass,part2_29_pass,part2_30_pass,part2_31_pass,part2_32_pass,part2_33_pass,part2_34_pass,part2_35_pass,part2_36_pass,part2_37_pass,part2_38_pass,part2_39_pass]
end F.PH5Support.Batch
