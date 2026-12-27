import Conjectures.TriangleLogSaving.Ph05.PH5Families2

namespace F.PH5Support.Batch
def part2_40 : List Family := [f2_40]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_40_pass : part2_40.all (familyOk 2) = true := by decide +kernel
def part2_41 : List Family := [f2_41]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_41_pass : part2_41.all (familyOk 2) = true := by decide +kernel
def part2_42 : List Family := [f2_42]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_42_pass : part2_42.all (familyOk 2) = true := by decide +kernel
def part2_43 : List Family := [f2_43]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_43_pass : part2_43.all (familyOk 2) = true := by decide +kernel
def part2_44 : List Family := [f2_44]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_44_pass : part2_44.all (familyOk 2) = true := by decide +kernel
def part2_45 : List Family := [f2_45]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_45_pass : part2_45.all (familyOk 2) = true := by decide +kernel
def part2_46 : List Family := [f2_46]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_46_pass : part2_46.all (familyOk 2) = true := by decide +kernel
def part2_47 : List Family := [f2_47]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_47_pass : part2_47.all (familyOk 2) = true := by decide +kernel
def part2_48 : List Family := [f2_48]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_48_pass : part2_48.all (familyOk 2) = true := by decide +kernel
def part2_49 : List Family := [f2_49]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_49_pass : part2_49.all (familyOk 2) = true := by decide +kernel
def part2_50 : List Family := [f2_50]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_50_pass : part2_50.all (familyOk 2) = true := by decide +kernel
def part2_51 : List Family := [f2_51]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_51_pass : part2_51.all (familyOk 2) = true := by decide +kernel
def part2_52 : List Family := [f2_52]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_52_pass : part2_52.all (familyOk 2) = true := by decide +kernel
def part2_53 : List Family := [f2_53]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_53_pass : part2_53.all (familyOk 2) = true := by decide +kernel
def part2_54 : List Family := [f2_54]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_54_pass : part2_54.all (familyOk 2) = true := by decide +kernel
def part2_55 : List Family := [f2_55]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_55_pass : part2_55.all (familyOk 2) = true := by decide +kernel
def part2_56 : List Family := [f2_56]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_56_pass : part2_56.all (familyOk 2) = true := by decide +kernel
def part2_57 : List Family := [f2_57]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_57_pass : part2_57.all (familyOk 2) = true := by decide +kernel
def part2_58 : List Family := [f2_58]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_58_pass : part2_58.all (familyOk 2) = true := by decide +kernel
def part2_59 : List Family := [f2_59]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_59_pass : part2_59.all (familyOk 2) = true := by decide +kernel
def part2_60 : List Family := [f2_60]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_60_pass : part2_60.all (familyOk 2) = true := by decide +kernel
def sheet2_2 : List Family := part2_40 ++ part2_41 ++ part2_42 ++ part2_43 ++ part2_44 ++ part2_45 ++ part2_46 ++ part2_47 ++ part2_48 ++ part2_49 ++ part2_50 ++ part2_51 ++ part2_52 ++ part2_53 ++ part2_54 ++ part2_55 ++ part2_56 ++ part2_57 ++ part2_58 ++ part2_59 ++ part2_60
theorem sheet2_2_pass : sheet2_2.all (familyOk 2) = true := by
  simp only [sheet2_2,List.all_append,Bool.and_self,part2_40_pass,part2_41_pass,part2_42_pass,part2_43_pass,part2_44_pass,part2_45_pass,part2_46_pass,part2_47_pass,part2_48_pass,part2_49_pass,part2_50_pass,part2_51_pass,part2_52_pass,part2_53_pass,part2_54_pass,part2_55_pass,part2_56_pass,part2_57_pass,part2_58_pass,part2_59_pass,part2_60_pass]
end F.PH5Support.Batch
