import Conjectures.TriangleLogSaving.Ph05.PH5RouteA

namespace F.PH5Route
open F.PH5Layout (doubleMenu tripleMenu pool)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch2_0 : ∀ x ∈ [2], checkedD 2 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch2_1 : ∀ x ∈ [4], checkedD 2 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch2_2 : ∀ x ∈ [8], checkedD 2 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch2_3 : ∀ x ∈ [9], checkedD 2 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch2_4 : ∀ x ∈ [13], checkedD 2 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch2_5 : ∀ x ∈ [14], checkedD 2 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch2_6 : ∀ x ∈ [15, 17], checkedD 2 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch2_7 : ∀ x ∈ [18, 19], checkedD 2 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch2_8 : ∀ x ∈ [20, 23], checkedD 2 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch2_9 : ∀ x ∈ [25, 27, 32], checkedD 2 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch2_10 : ∀ x ∈ [54, 55, 62, 63], checkedD 2 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch2_11 : ∀ x ∈ [67, 86, 87, 96, 101, 109, 110, 111, 126, 156, 157, 192, 193, 255, 292, 293, 312, 313, 482], checkedD 2 x = true := by decide +kernel
theorem d2 : ∀ x ∈ pool, checkedD 2 x = true :=
  join batch2_0 (join batch2_1 (join batch2_2 (join batch2_3 (join batch2_4 (join batch2_5 (join batch2_6 (join batch2_7 (join batch2_8 (join batch2_9 (join batch2_10 (batch2_11)))))))))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch3_0 : ∀ x ∈ [2], checkedD 3 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch3_1 : ∀ x ∈ [4], checkedD 3 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch3_2 : ∀ x ∈ [8], checkedD 3 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch3_3 : ∀ x ∈ [9], checkedD 3 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch3_4 : ∀ x ∈ [13], checkedD 3 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch3_5 : ∀ x ∈ [14], checkedD 3 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch3_6 : ∀ x ∈ [15, 17], checkedD 3 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch3_7 : ∀ x ∈ [18, 19], checkedD 3 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch3_8 : ∀ x ∈ [20, 23], checkedD 3 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch3_9 : ∀ x ∈ [25, 27, 32], checkedD 3 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch3_10 : ∀ x ∈ [54, 55, 62, 63], checkedD 3 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch3_11 : ∀ x ∈ [67, 86, 87, 96, 101, 109, 110, 111, 126, 156, 157, 192, 193, 255, 292, 293, 312, 313, 482], checkedD 3 x = true := by decide +kernel
theorem d3 : ∀ x ∈ pool, checkedD 3 x = true :=
  join batch3_0 (join batch3_1 (join batch3_2 (join batch3_3 (join batch3_4 (join batch3_5 (join batch3_6 (join batch3_7 (join batch3_8 (join batch3_9 (join batch3_10 (batch3_11)))))))))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem t0 : checkedT 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem t1 : checkedT 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem t2 : checkedT 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem t3 : checkedT 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem t4 : checkedT 4 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem t5 : checkedT 5 = true := by decide +kernel

theorem allT (a : Fin 6) : checkedT a = true := by
  fin_cases a
  · exact t0
  · exact t1
  · exact t2
  · exact t3
  · exact t4
  · exact t5

theorem index_exists {α : Type} {xs : List α} {x : α} (hx : x ∈ xs) :
    ∃ i : ℕ, (x,i) ∈ xs.zipIdx := by
  have h : x ∈ xs.zipIdx.map Prod.fst := by rw [List.zipIdx_map_fst]; exact hx
  obtain ⟨⟨y,i⟩,hi,e⟩ := List.mem_map.mp h
  change y = x at e
  exact ⟨i,e ▸ hi⟩

end F.PH5Route
