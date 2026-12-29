import Conjectures.TriangleLogSaving.Rt02.PosRow0
import Conjectures.TriangleLogSaving.Rt02.PosRow10
import Conjectures.TriangleLogSaving.Rt02.PosRow11
import Conjectures.TriangleLogSaving.Rt02.PosRow27
import Conjectures.TriangleLogSaving.Rt02.PosRow108
import Conjectures.TriangleLogSaving.Rt02.PosRow113
import Conjectures.TriangleLogSaving.Rt02.PosRow115
import Conjectures.TriangleLogSaving.Rt02.PosRow124
import Conjectures.TriangleLogSaving.Rt02.PosRow125
import Conjectures.TriangleLogSaving.Rt02.PosRow131
import Conjectures.TriangleLogSaving.Rt02.PosRow137
import Conjectures.TriangleLogSaving.Rt02.PosRow148
import Conjectures.TriangleLogSaving.Rt02.PosRow174
import Conjectures.TriangleLogSaving.Rt02.PosRow141
import Conjectures.TriangleLogSaving.Rt02.PosRow143
import Conjectures.TriangleLogSaving.Rt02.PosRow172
import Conjectures.TriangleLogSaving.Rt02.PosRow173

/- SPDX-License-Identifier: Apache-2.0
   RT02. Witnesses use the RQ10.Positive tag and permutation checks. -/
open Finset RQTenRefine
namespace RTTwoPos

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
theorem full : ∀ i ∈ rows, ∀ k ∈ RQTenData.denied10, Relax i (RQTenData.pick k) := by
  intro i hi
  simp only [rows, mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Row0.solve
  · exact Row10.solve
  · exact Row11.solve
  · exact Row27.solve
  · exact Row108.solve
  · exact Row113.solve
  · exact Row115.solve
  · exact Row124.solve
  · exact Row125.solve
  · exact Row131.solve
  · exact Row137.solve
  · exact Row148.solve
  · exact Row174.solve

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
theorem partial_rows : ∀ i ∈ extra, ∀ k ∈ safe, Relax i (RQTenData.pick k) := by
  intro i hi
  simp only [extra, mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact Row141.solve
  · exact Row143.solve
  · exact Row172.solve
  · exact Row173.solve

end RTTwoPos
