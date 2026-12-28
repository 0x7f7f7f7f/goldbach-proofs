import Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.Arithmetic
import Conjectures.OddPerfect.ZelinskyZ12Tail337Part1062Part1069.Chunk1063At1049989
import Conjectures.OddPerfect.ZelinskyZ12Tail337Part1062Part1069.Chunk1063At1249989
import Conjectures.OddPerfect.ZelinskyZ12Tail337Part1062Part1069.Chunk1063At1449989
import Conjectures.OddPerfect.ZelinskyZ12Tail337Part1062Part1069.Chunk1063At1649989
import Conjectures.OddPerfect.ZelinskyZ12Tail337Part1062Part1069.Chunk1063At1849989
import Conjectures.OddPerfect.ZelinskyZ12Tail337Part1062Part1069.Chunk1063At2049989
import Conjectures.OddPerfect.ZelinskyZ12Tail337Part1062Part1069.Chunk1063At2249989
import Conjectures.OddPerfect.ZelinskyZ12Tail337Part1062Part1069.Chunk1063At2449989
import Conjectures.OddPerfect.ZelinskyZ12Tail337Part1062Part1069.Chunk1063At2649989
import Conjectures.OddPerfect.ZelinskyZ12Tail337Part1062Part1069.Chunk1063At2849989
import Conjectures.OddPerfect.ZelinskyZ12Tail337Part1062Part1069.Chunk1063At3049989

namespace Conjectures.OddPerfect.ZelinskyZ12Tail337Part1062Part1069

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
theorem piece1062 : Span 17 337 1062 1063 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1063 : Span 17 337 1063 1064 :=
  Span.wide (t:=91348992) (p:=30449635) (a:=1049989) (b:=3149966) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join chain1063at1049989
 chain1063at1249989)
 (WideRows.Chain.join chain1063at1449989
 (WideRows.Chain.join chain1063at1649989
 chain1063at1849989)))
 (WideRows.Chain.join (WideRows.Chain.join chain1063at2049989
 (WideRows.Chain.join chain1063at2249989
 chain1063at2449989))
 (WideRows.Chain.join chain1063at2649989
 (WideRows.Chain.join chain1063at2849989
 chain1063at3049989))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1064 : Span 17 337 1064 1069 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)

end Conjectures.OddPerfect.ZelinskyZ12Tail337Part1062Part1069
