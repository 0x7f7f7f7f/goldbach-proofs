import Conjectures.TriangleLogSaving.Rq06.Pages
import Conjectures.TriangleLogSaving.Rq06.Exam
import Conjectures.TriangleLogSaving.Rq06.Check109
import Conjectures.TriangleLogSaving.Rq06.Check116
import Conjectures.TriangleLogSaving.Rq06.Check154
import Conjectures.TriangleLogSaving.Rq06.Check157

section
open Finset RQSixRefine
namespace RQSixData

set_option maxRecDepth 8192 in
set_option maxHeartbeats 14000000 in
lemma forbidden : ∀ J ∈ RQSix.hSet.powerset, ¬Good J →
    ∃ z ∈ [47,49,50,52], ∀ r ∈ range 53, r ≠ z →
      ∀ i ∈ [number.get r,nested.get r], i ∈ RQSix.bSet ∪ J ∧ i < 175 := by
  unfold Good
  decide +kernel

lemma closed {z : ℕ} (hz : z ∈ [47,49,50,52]) : Cleared (frame z) 0 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact check109
  · exact check116
  · exact check154
  · exact check157

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma negative {J : Finset ℕ} (hj : J ∈ RQSix.hSet.powerset) (h : Can fzero J) : Good J := by
  by_contra hbad
  obtain ⟨z,hz,ok⟩ := forbidden J hj hbad
  obtain ⟨g,ht,hs⟩ := h
  obtain ⟨σ,hp,hc,hl,cost⟩ := lower ht hs
  refine RQSixRefine.root (closed hz) (consistent hp hc z ?_)
  intro r hr e
  apply woven_of hp hc hl hr (complete r hr)
  intro i hi
  obtain ⟨hi',hbound⟩ := ok r (mem_range.mpr hr) e i hi
  exact cost i hi' hbound

lemma both :
    (∀ J ∈ RQSix.hSet.powerset, Can fzero J ↔ Good J) ∧
    Can (fun x => fzero (tau x)) RQSix.hSet :=
  ⟨fun _ hj => ⟨negative hj, positive hj⟩,extra⟩

end RQSixData
end
