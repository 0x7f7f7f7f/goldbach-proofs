import Conjectures.TriangleLogSaving.Rt01.LocalProof
import Conjectures.TriangleLogSaving.Rt01.Test0
import Conjectures.TriangleLogSaving.Rt01.Test1
import Conjectures.TriangleLogSaving.Rt01.Test2
import Conjectures.TriangleLogSaving.Rt01.Test3
import Conjectures.TriangleLogSaving.Rt01.Test4
import Conjectures.TriangleLogSaving.Rt01.Test5
import Conjectures.TriangleLogSaving.Rt01.Test6

noncomputable section
namespace RTTrace
open Finset RQTenRefine
open RQTenData (number nested third rowNo)
def five : Finset ℕ := {112,117,135,154,162}

def used : List ℕ := [16, 2, 11, 5, 32, 37, 22, 8, 41, 9, 29, 39, 40, 38, 33, 3, 24, 12, 45, 48, 19, 10, 51, 46, 30, 13, 31, 28, 34, 6, 43, 42, 27, 7, 25, 15, 44, 0, 36, 47, 1, 20, 49, 55, 65, 64, 58, 54]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
theorem numbers : ∀ k ∈ range 51,
    let r := rowNo layout k
    r < 73 ∧ r ∈ used ∧
    ∀ i ∈ [number.get r, nested.get r, third.get r],
      i ∈ RQTenPub.bSet ∪ five ∧ i < 175 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
theorem checks : ∀ r ∈ used, exam r = true := by
  simp only [used, List.forall_mem_cons]
  exact ⟨pass16, pass2, pass11, pass5, pass32, pass37, pass22, pass8, pass41, pass9, pass29, pass39, pass40, pass38, pass33, pass3, pass24, pass12, pass45, pass48, pass19, pass10, pass51, pass46, pass30, pass13, pass31, pass28, pass34, pass6, pass43, pass42, pass27, pass7, pass25, pass15, pass44, pass0, pass36, pass47, pass1, pass20, pass49, pass55, pass65, pass64, pass58, pass54, by simp⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem obstruction (bad : Cleared problem 0) : ¬RtGrid.can five := by
  rintro ⟨g, turns, low⟩
  obtain ⟨σ, legal, cov, law, prices⟩ := necessary turns low
  refine RQTenRefine.root bad (consistent legal cov layout ?_)
  intro k hk
  obtain ⟨bound, active, rule⟩ := numbers k (mem_range.mpr hk)
  refine ⟨bound, woven_of legal cov law bound (checks _ active) ?_⟩
  exact fun i hi => prices i (rule i hi).1 (rule i hi).2

end RTTrace
end
