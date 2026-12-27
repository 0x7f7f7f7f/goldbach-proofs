import Conjectures.TriangleLogSaving.Ph05.PH5ExceptionGrid

namespace F.PH5Exception.Grid
open Input
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem info0 : good 0 ∧ keep 0 [] = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem modes0 : ∀ t ∈ frames 0, valid 0 t := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem modes1 : ∀ t ∈ frames 1, valid 1 t := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part0_0 : (List.range' 0 40).all (sub 0) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part0_40 : (List.range' 40 65).all (sub 0) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part0_105 : (List.range' 105 25).all (sub 0) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part0_130 : (List.range' 130 20).all (sub 0) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part0_150 : (List.range' 150 15).all (sub 0) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part0_165 : (List.range' 165 15).all (sub 0) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part0_180 : (List.range' 180 16).all (sub 0) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem verified0 : checked 0 := by
  refine ⟨info0.1,modes0,info0.2,?_⟩
  have h : pool = List.range' 0 40 ++ List.range' 40 65 ++ List.range' 105 25 ++ List.range' 130 20 ++ List.range' 150 15 ++ List.range' 165 15 ++ List.range' 180 16 := by decide +kernel
  rw [h]
  simp only [List.all_append,part0_0,part0_40,part0_105,part0_130,part0_150,part0_165,part0_180,Bool.and_self]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem info2 : good 2 ∧ keep 2 [] = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem modes2 : ∀ t ∈ frames 2, valid 2 t := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part2_0 : (List.range' 0 40).all (sub 2) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part2_40 : (List.range' 40 65).all (sub 2) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part2_105 : (List.range' 105 25).all (sub 2) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part2_130 : (List.range' 130 20).all (sub 2) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part2_150 : (List.range' 150 15).all (sub 2) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part2_165 : (List.range' 165 15).all (sub 2) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part2_180 : (List.range' 180 16).all (sub 2) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem verified2 : checked 2 := by
  refine ⟨info2.1,modes2,info2.2,?_⟩
  have h : pool = List.range' 0 40 ++ List.range' 40 65 ++ List.range' 105 25 ++ List.range' 130 20 ++ List.range' 150 15 ++ List.range' 165 15 ++ List.range' 180 16 := by decide +kernel
  rw [h]
  simp only [List.all_append,part2_0,part2_40,part2_105,part2_130,part2_150,part2_165,part2_180,Bool.and_self]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem info3 : good 3 ∧ keep 3 [] = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem modes3 : ∀ t ∈ frames 3, valid 3 t := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem modes4 : ∀ t ∈ frames 4, valid 4 t := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part3_0 : (List.range' 0 40).all (sub 3) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part3_40 : (List.range' 40 65).all (sub 3) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part3_105 : (List.range' 105 25).all (sub 3) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part3_130 : (List.range' 130 20).all (sub 3) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part3_150 : (List.range' 150 15).all (sub 3) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part3_165 : (List.range' 165 15).all (sub 3) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part3_180 : (List.range' 180 16).all (sub 3) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem verified3 : checked 3 := by
  refine ⟨info3.1,modes3,info3.2,?_⟩
  have h : pool = List.range' 0 40 ++ List.range' 40 65 ++ List.range' 105 25 ++ List.range' 130 20 ++ List.range' 150 15 ++ List.range' 165 15 ++ List.range' 180 16 := by decide +kernel
  rw [h]
  simp only [List.all_append,part3_0,part3_40,part3_105,part3_130,part3_150,part3_165,part3_180,Bool.and_self]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem info5 : good 5 ∧ keep 5 [] = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem modes5 : ∀ t ∈ frames 5, valid 5 t := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem modes6 : ∀ t ∈ frames 6, valid 6 t := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part5_0 : (List.range' 0 40).all (sub 5) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part5_40 : (List.range' 40 65).all (sub 5) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part5_105 : (List.range' 105 25).all (sub 5) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part5_130 : (List.range' 130 20).all (sub 5) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part5_150 : (List.range' 150 15).all (sub 5) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part5_165 : (List.range' 165 15).all (sub 5) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part5_180 : (List.range' 180 16).all (sub 5) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem verified5 : checked 5 := by
  refine ⟨info5.1,modes5,info5.2,?_⟩
  have h : pool = List.range' 0 40 ++ List.range' 40 65 ++ List.range' 105 25 ++ List.range' 130 20 ++ List.range' 150 15 ++ List.range' 165 15 ++ List.range' 180 16 := by decide +kernel
  rw [h]
  simp only [List.all_append,part5_0,part5_40,part5_105,part5_130,part5_150,part5_165,part5_180,Bool.and_self]

end F.PH5Exception.Grid
