import Conjectures.TriangleLogSaving.Ph02.Summary
import Conjectures.TriangleLogSaving.Ph02.Positive
import Conjectures.TriangleLogSaving.Ph02.Sep
import Conjectures.TriangleLogSaving.Ph02.TestsX
import Conjectures.TriangleLogSaving.Ph02.LinesX
import Conjectures.TriangleLogSaving.Ph02.TrianglesX
import Conjectures.TriangleLogSaving.Ph02.EdgesX
import Conjectures.TriangleLogSaving.Ph02.TestsY
import Conjectures.TriangleLogSaving.Ph02.LinesY
import Conjectures.TriangleLogSaving.Ph02.TrianglesY
import Conjectures.TriangleLogSaving.Ph02.EdgesY

namespace PH2
open Finset F
open scoped Classical

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem fullX : Result tX badX 0 := by
  refine verified graphOkX nofourX indexOkX lowX validPairX ?_ validTriX agreeX firstX (by decide +kernel)
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
  · exact orth0X
  · exact orth1X
  · exact orth2X
  · exact orth3X

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem fullY : Result tY badY 1 := by
  refine verified graphOkY nofourY indexOkY lowY validPairY ?_ validTriY agreeY firstY (by decide +kernel)
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
  · exact orth0Y
  · exact orth1Y
  · exact orth2Y
  · exact orth3Y

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem complete :
    (∀ H ∈ ({X,Y} : Finset (Finset (Finset ℕ))), H.card = 15 ∧ H ⊆ E ∧
      free (B ∪ H) ∧ sep (B ∪ H) ∧ inj pos (B ∪ H) ∧ (danger H).card = 108) ∧
    (danger X \ danger Y) = {r 2} ∧ (danger Y \ danger X) = {r 12} ∧
    pairs X = ∅ ∧ pairs Y = {(r 74,{r 119,r 151})} := by
  obtain ⟨cx,cy,dx,dy⟩ := figures fullX (allDanger layoutX fullX lowerX)
    (allDanger layoutY fullY lowerY)
  refine ⟨?_,dx,dy,noneX fullX,oneY fullY special⟩
  intro H hh
  rw [mem_insert,mem_singleton] at hh
  rcases hh with rfl|rfl
  · exact ⟨sepX.1,sepX.2.1,layoutX ▸ fullX.noFour,sepX.2.2,layoutX ▸ fullX.unique,cx⟩
  · exact ⟨sepY.1,sepY.2.1,layoutY ▸ fullY.noFour,sepY.2.2,layoutY ▸ fullY.unique,cy⟩

end PH2
