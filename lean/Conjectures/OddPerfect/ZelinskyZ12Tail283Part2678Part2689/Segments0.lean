import Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.Arithmetic
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2678Part2689.Chunk2683At1177587
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2678Part2689.Chunk2683At1377587
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2678Part2689.Chunk2683At1577587
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2678Part2689.Chunk2683At1777587
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2678Part2689.Chunk2683At1977587
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2678Part2689.Chunk2683At2177587
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2678Part2689.Chunk2683At777587
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2678Part2689.Chunk2683At977587

namespace Conjectures.OddPerfect.ZelinskyZ12Tail283Part2678Part2689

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
theorem piece2678 : Span 17 283 2678 2683 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2683 : Span 17 283 2683 2684 :=
  Span.wide (t:=193618944) (p:=64539565) (a:=777587) (b:=2332759) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join chain2683at777587
 chain2683at977587)
 (WideRows.Chain.join chain2683at1177587
 chain2683at1377587))
 (WideRows.Chain.join (WideRows.Chain.join chain2683at1577587
 chain2683at1777587)
 (WideRows.Chain.join chain2683at1977587
 chain2683at2177587)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2684 : Span 17 283 2684 2689 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)

end Conjectures.OddPerfect.ZelinskyZ12Tail283Part2678Part2689
