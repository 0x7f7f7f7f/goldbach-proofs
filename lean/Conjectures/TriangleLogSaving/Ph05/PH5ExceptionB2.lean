import Conjectures.TriangleLogSaving.Ph05.PH5ExceptionGrid

namespace F.PH5Exception.Grid
open Input
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem info12 : good 12 ∧ keep 12 [] = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem modes12 : ∀ t ∈ frames 12, valid 12 t := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem modes13 : ∀ t ∈ frames 13, valid 13 t := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part12_0 : (List.range' 0 40).all (sub 12) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part12_40 : (List.range' 40 65).all (sub 12) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part12_105 : (List.range' 105 25).all (sub 12) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part12_130 : (List.range' 130 20).all (sub 12) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part12_150 : (List.range' 150 15).all (sub 12) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part12_165 : (List.range' 165 15).all (sub 12) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part12_180 : (List.range' 180 16).all (sub 12) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem verified12 : checked 12 := by
  refine ⟨info12.1,modes12,info12.2,?_⟩
  have h : pool = List.range' 0 40 ++ List.range' 40 65 ++ List.range' 105 25 ++ List.range' 130 20 ++ List.range' 150 15 ++ List.range' 165 15 ++ List.range' 180 16 := by decide +kernel
  rw [h]
  simp only [List.all_append,part12_0,part12_40,part12_105,part12_130,part12_150,part12_165,part12_180,Bool.and_self]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem info14 : good 14 ∧ keep 14 [] = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem modes14 : ∀ t ∈ frames 14, valid 14 t := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part14_0 : (List.range' 0 40).all (sub 14) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part14_40 : (List.range' 40 65).all (sub 14) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part14_105 : (List.range' 105 25).all (sub 14) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part14_130 : (List.range' 130 20).all (sub 14) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part14_150 : (List.range' 150 15).all (sub 14) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part14_165 : (List.range' 165 15).all (sub 14) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part14_180 : (List.range' 180 16).all (sub 14) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem verified14 : checked 14 := by
  refine ⟨info14.1,modes14,info14.2,?_⟩
  have h : pool = List.range' 0 40 ++ List.range' 40 65 ++ List.range' 105 25 ++ List.range' 130 20 ++ List.range' 150 15 ++ List.range' 165 15 ++ List.range' 180 16 := by decide +kernel
  rw [h]
  simp only [List.all_append,part14_0,part14_40,part14_105,part14_130,part14_150,part14_165,part14_180,Bool.and_self]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem info15 : good 15 ∧ keep 15 [] = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem modes15 : ∀ t ∈ frames 15, valid 15 t := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part15_0 : (List.range' 0 40).all (sub 15) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part15_40 : (List.range' 40 65).all (sub 15) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part15_105 : (List.range' 105 25).all (sub 15) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part15_130 : (List.range' 130 20).all (sub 15) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part15_150 : (List.range' 150 15).all (sub 15) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part15_165 : (List.range' 165 15).all (sub 15) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part15_180 : (List.range' 180 16).all (sub 15) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem verified15 : checked 15 := by
  refine ⟨info15.1,modes15,info15.2,?_⟩
  have h : pool = List.range' 0 40 ++ List.range' 40 65 ++ List.range' 105 25 ++ List.range' 130 20 ++ List.range' 150 15 ++ List.range' 165 15 ++ List.range' 180 16 := by decide +kernel
  rw [h]
  simp only [List.all_append,part15_0,part15_40,part15_105,part15_130,part15_150,part15_165,part15_180,Bool.and_self]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem info16 : good 16 ∧ keep 16 [] = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem modes16 : ∀ t ∈ frames 16, valid 16 t := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part16_0 : (List.range' 0 40).all (sub 16) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part16_40 : (List.range' 40 65).all (sub 16) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part16_105 : (List.range' 105 25).all (sub 16) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part16_130 : (List.range' 130 20).all (sub 16) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part16_150 : (List.range' 150 15).all (sub 16) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part16_165 : (List.range' 165 15).all (sub 16) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part16_180 : (List.range' 180 16).all (sub 16) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem verified16 : checked 16 := by
  refine ⟨info16.1,modes16,info16.2,?_⟩
  have h : pool = List.range' 0 40 ++ List.range' 40 65 ++ List.range' 105 25 ++ List.range' 130 20 ++ List.range' 150 15 ++ List.range' 165 15 ++ List.range' 180 16 := by decide +kernel
  rw [h]
  simp only [List.all_append,part16_0,part16_40,part16_105,part16_130,part16_150,part16_165,part16_180,Bool.and_self]

end F.PH5Exception.Grid
