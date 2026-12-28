import Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.Arithmetic
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2689Part2699.Chunk2689At1072147
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2689Part2699.Chunk2689At1272147
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2689Part2699.Chunk2689At472147
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2689Part2699.Chunk2689At672147
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2689Part2699.Chunk2689At872147
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2689Part2699.Chunk2693At374453
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2689Part2699.Chunk2693At574453
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2689Part2699.Chunk2693At774453
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2689Part2699.Chunk2693At974453

namespace Conjectures.OddPerfect.ZelinskyZ12Tail283Part2689Part2699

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
theorem piece2689 : Span 17 283 2689 2690 :=
  Span.wide (t:=194052096) (p:=64683895) (a:=472147) (b:=1416439) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join chain2689at472147
 chain2689at672147)
 (WideRows.Chain.join chain2689at872147
 (WideRows.Chain.join chain2689at1072147
 chain2689at1272147)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2690 : Span 17 283 2690 2693 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2693 : Span 17 283 2693 2694 :=
  Span.wide (t:=194340864) (p:=64780115) (a:=374453) (b:=1123358) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join chain2693at374453
 chain2693at574453)
 (WideRows.Chain.join chain2693at774453
 chain2693at974453))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2694 : Span 17 283 2694 2699 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)

end Conjectures.OddPerfect.ZelinskyZ12Tail283Part2689Part2699
