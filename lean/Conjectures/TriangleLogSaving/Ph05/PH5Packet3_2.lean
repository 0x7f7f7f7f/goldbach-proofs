import Conjectures.TriangleLogSaving.Ph05.PH5Families3

namespace F.PH5Support.Batch
def part3_41 : List Family := [f3_41]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_41_pass : part3_41.all (familyOk 3) = true := by decide +kernel
def part3_42 : List Family := [f3_42]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_42_pass : part3_42.all (familyOk 3) = true := by decide +kernel
def part3_43 : List Family := [f3_43]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_43_pass : part3_43.all (familyOk 3) = true := by decide +kernel
def part3_44 : List Family := [f3_44]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_44_pass : part3_44.all (familyOk 3) = true := by decide +kernel
def part3_45 : List Family := [f3_45]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_45_pass : part3_45.all (familyOk 3) = true := by decide +kernel
def part3_46 : List Family := [f3_46]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_46_pass : part3_46.all (familyOk 3) = true := by decide +kernel
def part3_47 : List Family := [f3_47]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_47_pass : part3_47.all (familyOk 3) = true := by decide +kernel
def part3_48 : List Family := [f3_48]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_48_pass : part3_48.all (familyOk 3) = true := by decide +kernel
def part3_49 : List Family := [f3_49]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_49_pass : part3_49.all (familyOk 3) = true := by decide +kernel
def part3_50 : List Family := [f3_50]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_50_pass : part3_50.all (familyOk 3) = true := by decide +kernel
def part3_51 : List Family := [f3_51]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_51_pass : part3_51.all (familyOk 3) = true := by decide +kernel
def part3_52 : List Family := [f3_52]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_52_pass : part3_52.all (familyOk 3) = true := by decide +kernel
def part3_53 : List Family := [f3_53]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_53_pass : part3_53.all (familyOk 3) = true := by decide +kernel
def part3_54 : List Family := [f3_54]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_54_pass : part3_54.all (familyOk 3) = true := by decide +kernel
def part3_55 : List Family := [f3_55]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_55_pass : part3_55.all (familyOk 3) = true := by decide +kernel
def part3_56 : List Family := [f3_56]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_56_pass : part3_56.all (familyOk 3) = true := by decide +kernel
def part3_57 : List Family := [f3_57]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_57_pass : part3_57.all (familyOk 3) = true := by decide +kernel
def part3_58 : List Family := [f3_58]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_58_pass : part3_58.all (familyOk 3) = true := by decide +kernel
def part3_59 : List Family := [f3_59]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_59_pass : part3_59.all (familyOk 3) = true := by decide +kernel
def part3_60 : List Family := [f3_60]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_60_pass : part3_60.all (familyOk 3) = true := by decide +kernel
def part3_61 : List Family := [f3_61]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_61_pass : part3_61.all (familyOk 3) = true := by decide +kernel
def part3_62 : List Family := [f3_62]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_62_pass : part3_62.all (familyOk 3) = true := by decide +kernel
def part3_63 : List Family := [f3_63]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_63_pass : part3_63.all (familyOk 3) = true := by decide +kernel
def sheet3_2 : List Family := part3_41 ++ part3_42 ++ part3_43 ++ part3_44 ++ part3_45 ++ part3_46 ++ part3_47 ++ part3_48 ++ part3_49 ++ part3_50 ++ part3_51 ++ part3_52 ++ part3_53 ++ part3_54 ++ part3_55 ++ part3_56 ++ part3_57 ++ part3_58 ++ part3_59 ++ part3_60 ++ part3_61 ++ part3_62 ++ part3_63
theorem sheet3_2_pass : sheet3_2.all (familyOk 3) = true := by
  simp only [sheet3_2,List.all_append,Bool.and_self,part3_41_pass,part3_42_pass,part3_43_pass,part3_44_pass,part3_45_pass,part3_46_pass,part3_47_pass,part3_48_pass,part3_49_pass,part3_50_pass,part3_51_pass,part3_52_pass,part3_53_pass,part3_54_pass,part3_55_pass,part3_56_pass,part3_57_pass,part3_58_pass,part3_59_pass,part3_60_pass,part3_61_pass,part3_62_pass,part3_63_pass]
end F.PH5Support.Batch
