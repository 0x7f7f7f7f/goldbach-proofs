import Conjectures.TriangleLogSaving.Rt05.Positive
import Conjectures.TriangleLogSaving.Rt05.PairResult

open Finset RQTenData
open scoped Classical
noncomputable section
namespace RTFive

def badPairs := (BadMasks.map pick).toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem badCount : badPairs.card = 33 ∧ ∀ m ∈ BadMasks, (pick m).card = 2 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem doubleCount :
    (cols.powerset.filter fun J => J.card = 2 ∧ ¬ Ext (Draw swapVal) J).card = 33 := by
  have identify : (cols.powerset.filter fun J => J.card = 2 ∧ ¬ Ext (Draw swapVal) J)
      = badPairs := by
    ext J
    simp only [mem_filter,badPairs,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨hj,h2,hno⟩
      by_contra h
      apply hno
      apply second.2.2.2 J hj h2
      rintro ⟨m,hm,hj'⟩
      exact h ⟨m,hm,hj'.symm⟩
    rintro ⟨m,hm,rfl⟩
    exact ⟨mem_powerset.mpr (pick_subset m),badCount.2 m hm,RTFiveFixed.allBad m hm⟩
  rw [identify]
  exact badCount.1

end RTFive
end
