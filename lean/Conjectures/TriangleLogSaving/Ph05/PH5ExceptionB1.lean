import Conjectures.TriangleLogSaving.Ph05.PH5ExceptionGrid

namespace F.PH5Exception.Grid
open Input
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem info7 : good 7 ∧ keep 7 [] = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem modes7 : ∀ t ∈ frames 7, valid 7 t := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part7_0 : (List.range' 0 40).all (sub 7) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part7_40 : (List.range' 40 65).all (sub 7) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part7_105 : (List.range' 105 25).all (sub 7) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part7_130 : (List.range' 130 20).all (sub 7) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part7_150 : (List.range' 150 15).all (sub 7) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part7_165 : (List.range' 165 15).all (sub 7) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part7_180 : (List.range' 180 16).all (sub 7) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem verified7 : checked 7 := by
  refine ⟨info7.1,modes7,info7.2,?_⟩
  have h : pool = List.range' 0 40 ++ List.range' 40 65 ++ List.range' 105 25 ++ List.range' 130 20 ++ List.range' 150 15 ++ List.range' 165 15 ++ List.range' 180 16 := by decide +kernel
  rw [h]
  simp only [List.all_append,part7_0,part7_40,part7_105,part7_130,part7_150,part7_165,part7_180,Bool.and_self]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem info8 : good 8 ∧ keep 8 [] = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem modes8_0 : ∀ t ∈ List.range' 0 8, valid 8 t := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem modes8_8 : ∀ t ∈ List.range' 8 8, valid 8 t := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem modes8_16 : ∀ t ∈ List.range' 16 8, valid 8 t := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem modes8_24 : ∀ t ∈ List.range' 24 8, valid 8 t := by decide +kernel
theorem modes8 : ∀ t ∈ frames 8, valid 8 t := by
  have eq : frames 8 = List.range' 0 8 ++ (List.range' 8 8 ++
      (List.range' 16 8 ++ List.range' 24 8)) := by decide +kernel
  rw [eq]
  simp only [List.forall_mem_append]
  exact ⟨modes8_0,modes8_8,modes8_16,modes8_24⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part8_0 : (List.range' 0 40).all (sub 8) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part8_40 : (List.range' 40 65).all (sub 8) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part8_105 : (List.range' 105 25).all (sub 8) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part8_130 : (List.range' 130 20).all (sub 8) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part8_150 : (List.range' 150 15).all (sub 8) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part8_165 : (List.range' 165 15).all (sub 8) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part8_180 : (List.range' 180 16).all (sub 8) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem verified8 : checked 8 := by
  refine ⟨info8.1,modes8,info8.2,?_⟩
  have h : pool = List.range' 0 40 ++ List.range' 40 65 ++ List.range' 105 25 ++ List.range' 130 20 ++ List.range' 150 15 ++ List.range' 165 15 ++ List.range' 180 16 := by decide +kernel
  rw [h]
  simp only [List.all_append,part8_0,part8_40,part8_105,part8_130,part8_150,part8_165,part8_180,Bool.and_self]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem info9 : good 9 ∧ keep 9 [] = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem modes9 : ∀ t ∈ frames 9, valid 9 t := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part9_0 : (List.range' 0 40).all (sub 9) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part9_40 : (List.range' 40 65).all (sub 9) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part9_105 : (List.range' 105 25).all (sub 9) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part9_130 : (List.range' 130 20).all (sub 9) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part9_150 : (List.range' 150 15).all (sub 9) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part9_165 : (List.range' 165 15).all (sub 9) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part9_180 : (List.range' 180 16).all (sub 9) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem verified9 : checked 9 := by
  refine ⟨info9.1,modes9,info9.2,?_⟩
  have h : pool = List.range' 0 40 ++ List.range' 40 65 ++ List.range' 105 25 ++ List.range' 130 20 ++ List.range' 150 15 ++ List.range' 165 15 ++ List.range' 180 16 := by decide +kernel
  rw [h]
  simp only [List.all_append,part9_0,part9_40,part9_105,part9_130,part9_150,part9_165,part9_180,Bool.and_self]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem info10 : good 10 ∧ keep 10 [] = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem modes10 : ∀ t ∈ frames 10, valid 10 t := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem modes11 : ∀ t ∈ frames 11, valid 11 t := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part10_0 : (List.range' 0 40).all (sub 10) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part10_40 : (List.range' 40 65).all (sub 10) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part10_105 : (List.range' 105 25).all (sub 10) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part10_130 : (List.range' 130 20).all (sub 10) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part10_150 : (List.range' 150 15).all (sub 10) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part10_165 : (List.range' 165 15).all (sub 10) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part10_180 : (List.range' 180 16).all (sub 10) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem verified10 : checked 10 := by
  refine ⟨info10.1,modes10,info10.2,?_⟩
  have h : pool = List.range' 0 40 ++ List.range' 40 65 ++ List.range' 105 25 ++ List.range' 130 20 ++ List.range' 150 15 ++ List.range' 165 15 ++ List.range' 180 16 := by decide +kernel
  rw [h]
  simp only [List.all_append,part10_0,part10_40,part10_105,part10_130,part10_150,part10_165,part10_180,Bool.and_self]

end F.PH5Exception.Grid
