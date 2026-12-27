import Conjectures.TriangleLogSaving.Ph05.PH5ExceptionGrid

namespace F.PH5Exception.Grid
open Input
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem info22 : good 22 ∧ keep 22 [] = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem modes22 : ∀ t ∈ frames 22, valid 22 t := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part22_0 : (List.range' 0 40).all (sub 22) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part22_40 : (List.range' 40 65).all (sub 22) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part22_105 : (List.range' 105 25).all (sub 22) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part22_130 : (List.range' 130 20).all (sub 22) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part22_150 : (List.range' 150 15).all (sub 22) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part22_165 : (List.range' 165 15).all (sub 22) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part22_180 : (List.range' 180 16).all (sub 22) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem verified22 : checked 22 := by
  refine ⟨info22.1,modes22,info22.2,?_⟩
  have h : pool = List.range' 0 40 ++ List.range' 40 65 ++ List.range' 105 25 ++ List.range' 130 20 ++ List.range' 150 15 ++ List.range' 165 15 ++ List.range' 180 16 := by decide +kernel
  rw [h]
  simp only [List.all_append,part22_0,part22_40,part22_105,part22_130,part22_150,part22_165,part22_180,Bool.and_self]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem info23 : good 23 ∧ keep 23 [] = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem modes23 : ∀ t ∈ frames 23, valid 23 t := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part23_0 : (List.range' 0 40).all (sub 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part23_40 : (List.range' 40 65).all (sub 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part23_105 : (List.range' 105 25).all (sub 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part23_130 : (List.range' 130 20).all (sub 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part23_150 : (List.range' 150 15).all (sub 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part23_165 : (List.range' 165 15).all (sub 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part23_180 : (List.range' 180 16).all (sub 23) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem verified23 : checked 23 := by
  refine ⟨info23.1,modes23,info23.2,?_⟩
  have h : pool = List.range' 0 40 ++ List.range' 40 65 ++ List.range' 105 25 ++ List.range' 130 20 ++ List.range' 150 15 ++ List.range' 165 15 ++ List.range' 180 16 := by decide +kernel
  rw [h]
  simp only [List.all_append,part23_0,part23_40,part23_105,part23_130,part23_150,part23_165,part23_180,Bool.and_self]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem info24 : good 24 ∧ keep 24 [] = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem modes24 : ∀ t ∈ frames 24, valid 24 t := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem modes25 : ∀ t ∈ frames 25, valid 25 t := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part24_0 : (List.range' 0 40).all (sub 24) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part24_40 : (List.range' 40 65).all (sub 24) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part24_105 : (List.range' 105 25).all (sub 24) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part24_130 : (List.range' 130 20).all (sub 24) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part24_150 : (List.range' 150 15).all (sub 24) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part24_165 : (List.range' 165 15).all (sub 24) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part24_180 : (List.range' 180 16).all (sub 24) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem verified24 : checked 24 := by
  refine ⟨info24.1,modes24,info24.2,?_⟩
  have h : pool = List.range' 0 40 ++ List.range' 40 65 ++ List.range' 105 25 ++ List.range' 130 20 ++ List.range' 150 15 ++ List.range' 165 15 ++ List.range' 180 16 := by decide +kernel
  rw [h]
  simp only [List.all_append,part24_0,part24_40,part24_105,part24_130,part24_150,part24_165,part24_180,Bool.and_self]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem info26 : good 26 ∧ keep 26 [] = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem modes26 : ∀ t ∈ frames 26, valid 26 t := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem modes27 : ∀ t ∈ frames 27, valid 27 t := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part26_0 : (List.range' 0 40).all (sub 26) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part26_40 : (List.range' 40 65).all (sub 26) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part26_105 : (List.range' 105 25).all (sub 26) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part26_130 : (List.range' 130 20).all (sub 26) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part26_150 : (List.range' 150 15).all (sub 26) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part26_165 : (List.range' 165 15).all (sub 26) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part26_180 : (List.range' 180 16).all (sub 26) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem verified26 : checked 26 := by
  refine ⟨info26.1,modes26,info26.2,?_⟩
  have h : pool = List.range' 0 40 ++ List.range' 40 65 ++ List.range' 105 25 ++ List.range' 130 20 ++ List.range' 150 15 ++ List.range' 165 15 ++ List.range' 180 16 := by decide +kernel
  rw [h]
  simp only [List.all_append,part26_0,part26_40,part26_105,part26_130,part26_150,part26_165,part26_180,Bool.and_self]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem info28 : good 28 ∧ keep 28 [] = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem modes28 : ∀ t ∈ frames 28, valid 28 t := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part28_0 : (List.range' 0 40).all (sub 28) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part28_40 : (List.range' 40 65).all (sub 28) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part28_105 : (List.range' 105 25).all (sub 28) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part28_130 : (List.range' 130 20).all (sub 28) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part28_150 : (List.range' 150 15).all (sub 28) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part28_165 : (List.range' 165 15).all (sub 28) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part28_180 : (List.range' 180 16).all (sub 28) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem verified28 : checked 28 := by
  refine ⟨info28.1,modes28,info28.2,?_⟩
  have h : pool = List.range' 0 40 ++ List.range' 40 65 ++ List.range' 105 25 ++ List.range' 130 20 ++ List.range' 150 15 ++ List.range' 165 15 ++ List.range' 180 16 := by decide +kernel
  rw [h]
  simp only [List.all_append,part28_0,part28_40,part28_105,part28_130,part28_150,part28_165,part28_180,Bool.and_self]

end F.PH5Exception.Grid
