import Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.Arithmetic
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2021Part2029.Chunk2027At1013148
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2021Part2029.Chunk2027At1213148
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2021Part2029.Chunk2027At1413148
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2021Part2029.Chunk2027At1613148
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2021Part2029.Chunk2027At1813148
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2021Part2029.Chunk2027At613148
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2021Part2029.Chunk2027At813148

namespace Conjectures.OddPerfect.ZelinskyZ12Tail293Part2021Part2029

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
theorem piece2021 : Span 17 293 2021 2027 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2027 : Span 17 293 2027 2028 :=
  Span.wide (t:=151447552) (p:=50482435) (a:=613148) (b:=1839444) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join chain2027at613148
 (WideRows.Chain.join chain2027at813148
 chain2027at1013148))
 (WideRows.Chain.join (WideRows.Chain.join chain2027at1213148
 chain2027at1413148)
 (WideRows.Chain.join chain2027at1613148
 chain2027at1813148)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2028 : Span 17 293 2028 2029 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)

end Conjectures.OddPerfect.ZelinskyZ12Tail293Part2021Part2029
