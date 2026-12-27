import Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.Arithmetic
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2029Part2053.Chunk2029At1072265
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2029Part2053.Chunk2029At1272265
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2029Part2053.Chunk2029At472265
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2029Part2053.Chunk2029At672265
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2029Part2053.Chunk2029At872265
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2029Part2053.Chunk2039At220470
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2029Part2053.Chunk2039At420470
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2029Part2053.Chunk2039At620470

namespace Conjectures.OddPerfect.ZelinskyZ12Tail293Part2029Part2053

open Conjectures.OddPerfect.ZelinskyZ12Tail353Middle Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.SmallRows
open Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.SmallRows

private theorem emptyByGcd {c d a b : ℕ} (hl : 512 < a) (_hr : b ≤ a + 2^10)
    (h : ∀ k ∈ Finset.Ico a b, Zed08.gcdSmall 7 k = true →
      3 % Nat.gcd (baseP c d) (k-1) ≠ 0) : Span c d a b := by
  intro x hx hy hpx hg
  have hs : Zed08.gcdSmall 7 x = true :=
    Zed08.gcdSmall_of_prime hpx (by norm_num; omega)
  exact (h x (Finset.mem_Ico.mpr ⟨hx,hy⟩) hs hg).elim

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2029 : Span 17 293 2029 2030 :=
  Span.wide (t:=151597056) (p:=50532245) (a:=472265) (b:=1416795) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join chain2029at472265
 chain2029at672265)
 (WideRows.Chain.join chain2029at872265
 (WideRows.Chain.join chain2029at1072265
 chain2029at1272265)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2030 : Span 17 293 2030 2039 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2039 : Span 17 293 2039 2040 :=
  Span.wide (t:=152344576) (p:=50781295) (a:=220470) (b:=661410) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join chain2039at220470
 (WideRows.Chain.join chain2039at420470
 chain2039at620470))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2040 : Span 17 293 2040 2053 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)

end Conjectures.OddPerfect.ZelinskyZ12Tail293Part2029Part2053
