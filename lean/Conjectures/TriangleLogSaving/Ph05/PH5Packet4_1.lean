import Conjectures.TriangleLogSaving.Ph05.PH5Families4

namespace F.PH5Support.Batch
def part4_13 : List Family := [f4_13]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part4_13_pass : part4_13.all (familyOk 4) = true := by decide +kernel
def part4_14 : List Family := [f4_14]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part4_14_pass : part4_14.all (familyOk 4) = true := by decide +kernel
def part4_15 : List Family := [f4_15]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part4_15_pass : part4_15.all (familyOk 4) = true := by decide +kernel
def part4_16 : List Family := [f4_16]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part4_16_pass : part4_16.all (familyOk 4) = true := by decide +kernel
def part4_17 : List Family := [f4_17]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part4_17_pass : part4_17.all (familyOk 4) = true := by decide +kernel
def part4_18 : List Family := [f4_18]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part4_18_pass : part4_18.all (familyOk 4) = true := by decide +kernel
def part4_19 : List Family := [f4_19]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part4_19_pass : part4_19.all (familyOk 4) = true := by decide +kernel
def part4_20 : List Family := [f4_20]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part4_20_pass : part4_20.all (familyOk 4) = true := by decide +kernel
def part4_21 : List Family := [f4_21]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part4_21_pass : part4_21.all (familyOk 4) = true := by decide +kernel
def part4_22 : List Family := [f4_22]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part4_22_pass : part4_22.all (familyOk 4) = true := by decide +kernel
def part4_23 : List Family := [f4_23]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part4_23_pass : part4_23.all (familyOk 4) = true := by decide +kernel
def part4_24 : List Family := [f4_24]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part4_24_pass : part4_24.all (familyOk 4) = true := by decide +kernel
def part4_25 : List Family := [f4_25]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part4_25_pass : part4_25.all (familyOk 4) = true := by decide +kernel
def part4_26 : List Family := [f4_26]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part4_26_pass : part4_26.all (familyOk 4) = true := by decide +kernel
def part4_27 : List Family := [f4_27]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part4_27_pass : part4_27.all (familyOk 4) = true := by decide +kernel
def part4_28 : List Family := [f4_28]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part4_28_pass : part4_28.all (familyOk 4) = true := by decide +kernel
def part4_29 : List Family := [f4_29]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part4_29_pass : part4_29.all (familyOk 4) = true := by decide +kernel
def part4_30 : List Family := [f4_30]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part4_30_pass : part4_30.all (familyOk 4) = true := by decide +kernel
def sheet4_1 : List Family := part4_13 ++ part4_14 ++ part4_15 ++ part4_16 ++ part4_17 ++ part4_18 ++ part4_19 ++ part4_20 ++ part4_21 ++ part4_22 ++ part4_23 ++ part4_24 ++ part4_25 ++ part4_26 ++ part4_27 ++ part4_28 ++ part4_29 ++ part4_30
theorem sheet4_1_pass : sheet4_1.all (familyOk 4) = true := by
  simp only [sheet4_1,List.all_append,Bool.and_self,part4_13_pass,part4_14_pass,part4_15_pass,part4_16_pass,part4_17_pass,part4_18_pass,part4_19_pass,part4_20_pass,part4_21_pass,part4_22_pass,part4_23_pass,part4_24_pass,part4_25_pass,part4_26_pass,part4_27_pass,part4_28_pass,part4_29_pass,part4_30_pass]
end F.PH5Support.Batch
