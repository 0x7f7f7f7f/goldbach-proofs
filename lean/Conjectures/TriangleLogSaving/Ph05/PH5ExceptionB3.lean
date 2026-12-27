import Conjectures.TriangleLogSaving.Ph05.PH5ExceptionGrid

namespace F.PH5Exception.Grid
open Input
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem info17 : good 17 ∧ keep 17 [] = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem modes17 : ∀ t ∈ frames 17, valid 17 t := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem modes20 : ∀ t ∈ frames 20, valid 20 t := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part17_0 : (List.range' 0 40).all (sub 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part17_40 : (List.range' 40 65).all (sub 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part17_105 : (List.range' 105 25).all (sub 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part17_130 : (List.range' 130 20).all (sub 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part17_150 : (List.range' 150 15).all (sub 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part17_165 : (List.range' 165 15).all (sub 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part17_180 : (List.range' 180 16).all (sub 17) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem verified17 : checked 17 := by
  refine ⟨info17.1,modes17,info17.2,?_⟩
  have h : pool = List.range' 0 40 ++ List.range' 40 65 ++ List.range' 105 25 ++ List.range' 130 20 ++ List.range' 150 15 ++ List.range' 165 15 ++ List.range' 180 16 := by decide +kernel
  rw [h]
  simp only [List.all_append,part17_0,part17_40,part17_105,part17_130,part17_150,part17_165,part17_180,Bool.and_self]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem info18 : good 18 ∧ keep 18 [] = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem modes18_0 : ∀ t ∈ List.range' 0 8, valid 18 t := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem modes18_8 : ∀ t ∈ List.range' 8 8, valid 18 t := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem modes18_16 : ∀ t ∈ List.range' 16 8, valid 18 t := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem modes18_24 : ∀ t ∈ List.range' 24 8, valid 18 t := by decide +kernel
theorem modes18 : ∀ t ∈ frames 18, valid 18 t := by
  have eq : frames 18 = List.range' 0 8 ++ (List.range' 8 8 ++
      (List.range' 16 8 ++ List.range' 24 8)) := by decide +kernel
  rw [eq]
  simp only [List.forall_mem_append]
  exact ⟨modes18_0,modes18_8,modes18_16,modes18_24⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part18_0 : (List.range' 0 40).all (sub 18) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part18_40 : (List.range' 40 65).all (sub 18) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part18_105 : (List.range' 105 25).all (sub 18) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part18_130 : (List.range' 130 20).all (sub 18) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part18_150 : (List.range' 150 15).all (sub 18) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part18_165 : (List.range' 165 15).all (sub 18) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part18_180 : (List.range' 180 16).all (sub 18) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem verified18 : checked 18 := by
  refine ⟨info18.1,modes18,info18.2,?_⟩
  have h : pool = List.range' 0 40 ++ List.range' 40 65 ++ List.range' 105 25 ++ List.range' 130 20 ++ List.range' 150 15 ++ List.range' 165 15 ++ List.range' 180 16 := by decide +kernel
  rw [h]
  simp only [List.all_append,part18_0,part18_40,part18_105,part18_130,part18_150,part18_165,part18_180,Bool.and_self]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem info19 : good 19 ∧ keep 19 [] = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem modes19 : ∀ t ∈ frames 19, valid 19 t := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part19_0 : (List.range' 0 40).all (sub 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part19_40 : (List.range' 40 65).all (sub 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part19_105 : (List.range' 105 25).all (sub 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part19_130 : (List.range' 130 20).all (sub 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part19_150 : (List.range' 150 15).all (sub 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part19_165 : (List.range' 165 15).all (sub 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part19_180 : (List.range' 180 16).all (sub 19) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem verified19 : checked 19 := by
  refine ⟨info19.1,modes19,info19.2,?_⟩
  have h : pool = List.range' 0 40 ++ List.range' 40 65 ++ List.range' 105 25 ++ List.range' 130 20 ++ List.range' 150 15 ++ List.range' 165 15 ++ List.range' 180 16 := by decide +kernel
  rw [h]
  simp only [List.all_append,part19_0,part19_40,part19_105,part19_130,part19_150,part19_165,part19_180,Bool.and_self]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem info21 : good 21 ∧ keep 21 [] = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem modes21 : ∀ t ∈ frames 21, valid 21 t := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part21_0 : (List.range' 0 40).all (sub 21) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part21_40 : (List.range' 40 65).all (sub 21) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part21_105 : (List.range' 105 25).all (sub 21) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part21_130 : (List.range' 130 20).all (sub 21) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part21_150 : (List.range' 150 15).all (sub 21) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part21_165 : (List.range' 165 15).all (sub 21) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem part21_180 : (List.range' 180 16).all (sub 21) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem verified21 : checked 21 := by
  refine ⟨info21.1,modes21,info21.2,?_⟩
  have h : pool = List.range' 0 40 ++ List.range' 40 65 ++ List.range' 105 25 ++ List.range' 130 20 ++ List.range' 150 15 ++ List.range' 165 15 ++ List.range' 180 16 := by decide +kernel
  rw [h]
  simp only [List.all_append,part21_0,part21_40,part21_105,part21_130,part21_150,part21_165,part21_180,Bool.and_self]

end F.PH5Exception.Grid
