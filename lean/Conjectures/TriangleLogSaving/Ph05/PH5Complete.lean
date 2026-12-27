import Conjectures.TriangleLogSaving.Ph05.PH5Assembly
import Conjectures.TriangleLogSaving.Ph05.PH5ExceptionB0
import Conjectures.TriangleLogSaving.Ph05.PH5ExceptionB1
import Conjectures.TriangleLogSaving.Ph05.PH5ExceptionB2
import Conjectures.TriangleLogSaving.Ph05.PH5ExceptionB3
import Conjectures.TriangleLogSaving.Ph05.PH5ExceptionB4
import Conjectures.TriangleLogSaving.Ph05.PH5Full
import Conjectures.TriangleLogSaving.Ph05.PH5Remainder
import Conjectures.TriangleLogSaving.Ph05.PH5Small

/- PH5ExceptionDone -/
section
namespace F.PH5Exception.Grid

theorem verified1 : checked 1 := share (k := 1) (h := 0) rfl verified0 modes1
theorem verified4 : checked 4 := share (k := 4) (h := 3) rfl verified3 modes4
theorem verified6 : checked 6 := share (k := 6) (h := 5) rfl verified5 modes6
theorem verified11 : checked 11 := share (k := 11) (h := 10) rfl verified10 modes11
theorem verified13 : checked 13 := share (k := 13) (h := 12) rfl verified12 modes13
theorem verified20 : checked 20 := share (k := 20) (h := 17) rfl verified17 modes20
theorem verified25 : checked 25 := share (k := 25) (h := 24) rfl verified24 modes25
theorem verified27 : checked 27 := share (k := 27) (h := 26) rfl verified26 modes27

set_option maxRecDepth 4096 in
theorem all_verified : ∀ k ∈ sheets, checked k := by
  intro k hk
  have members : sheets = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] := by decide +kernel
  rw [members] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact verified0
  · exact verified1
  · exact verified2
  · exact verified3
  · exact verified4
  · exact verified5
  · exact verified6
  · exact verified7
  · exact verified8
  · exact verified9
  · exact verified10
  · exact verified11
  · exact verified12
  · exact verified13
  · exact verified14
  · exact verified15
  · exact verified16
  · exact verified17
  · exact verified18
  · exact verified19
  · exact verified20
  · exact verified21
  · exact verified22
  · exact verified23
  · exact verified24
  · exact verified25
  · exact verified26
  · exact verified27
  · exact verified28

end F.PH5Exception.Grid

namespace F.PH5Exception

theorem safe_ex {M : PH5Merge.Rows} {a j h v : ℕ} {Z : List ℕ}
    (ha : a ∈ PH5Clean.p3) (hj : j ∈ PH5Clean.js)
    (ex : exceptional h v Z = true) (sub : B ⊆ M)
    (contains : ∀ i ∈ Z ++ [4117,849,408,667,h,h+4681,v,a,j], PH5Reduce.row i ∈ M)
    (hf : free M) : safe pos M :=
  Grid.conclude Grid.all_verified ha hj ex sub contains hf

end F.PH5Exception
end

/- PH5Complete -/
section
namespace F.PH5Layout
open F.PH5Merge (Rows act optimum exchanges)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem all_exchanges (H : Rows) (ho : H ∈ optimum) (ha : (act H).card = 9) :
    exchanges H := by
  refine assemble ?_ ?_ ?_ H ho ha
  · intro a i hi
    exact PH5Support.approved_index hi
  · intro M a j h v Z hA hj ex sub cover hf
    exact PH5Exception.safe_ex hA hj ex sub cover hf
  intro M p h j Z hM sp gr hz
  exact exchange424 hM sp gr hz

end F.PH5Layout
end
