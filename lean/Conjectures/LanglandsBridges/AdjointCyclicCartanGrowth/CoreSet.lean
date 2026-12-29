import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Alphabet
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Counts

noncomputable section
open scoped Classical
namespace ACG

def core : Finset Letter := Finset.univ.filter fun x => (degree x).natAbs ≤ 23

theorem mem_core {x : Letter} : x ∈ core ↔ (degree x).natAbs ≤ 23 := by
  simp [core]

end ACG
