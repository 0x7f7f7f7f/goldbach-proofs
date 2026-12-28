import Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.Arithmetic
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf0
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf1
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf10
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf11
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf12
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf13
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf14
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf15
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf16
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf17
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf18
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf19
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf2
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf20
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf21
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf22
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf23
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf24
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf25
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf26
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf27
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf28
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf29
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf3
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf30
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf31
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf32
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf33
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf34
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf35
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf36
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf37
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf38
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf39
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf4
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf40
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf41
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf42
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf43
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf44
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf5
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf6
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf7
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf8
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388.Leaf9

namespace Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388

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
theorem piece788 : Span 17 379 788 797 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece797 : Span 17 379 797 798 :=
  Span.wide (t:=77027328) (p:=25675355) (a:=60988) (b:=182963) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x797l60988)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x797l61988)
 (WideRows.Chain.leaf row379x797l62988)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x797l63988)
 (WideRows.Chain.leaf row379x797l64988))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x797l65988)
 (WideRows.Chain.leaf row379x797l66988))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x797l67988)
 (WideRows.Chain.leaf row379x797l68988))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x797l69988)
 (WideRows.Chain.leaf row379x797l70988)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x797l71988)
 (WideRows.Chain.leaf row379x797l72988))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x797l73988)
 (WideRows.Chain.leaf row379x797l74988)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x797l75988)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x797l76988)
 (WideRows.Chain.leaf row379x797l77988)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x797l78988)
 (WideRows.Chain.leaf row379x797l79988))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x797l80988)
 (WideRows.Chain.leaf row379x797l81988))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x797l82988)
 (WideRows.Chain.leaf row379x797l83988))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x797l84988)
 (WideRows.Chain.leaf row379x797l85988)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x797l86988)
 (WideRows.Chain.leaf row379x797l87988))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x797l88988)
 (WideRows.Chain.leaf row379x797l89988))))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x797l90988)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x797l91988)
 (WideRows.Chain.leaf row379x797l92988)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x797l93988)
 (WideRows.Chain.leaf row379x797l94988))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x797l95988)
 (WideRows.Chain.leaf row379x797l96988))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x797l97988)
 (WideRows.Chain.leaf row379x797l98988))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x797l99988)
 (WideRows.Chain.leaf row379x797l100988)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x797l101988)
 (WideRows.Chain.leaf row379x797l102988))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x797l103988)
 (WideRows.Chain.leaf row379x797l104988)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x797l105988)
 (WideRows.Chain.leaf row379x797l106988))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x797l107988)
 (WideRows.Chain.leaf row379x797l108988)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x797l109988)
 (WideRows.Chain.leaf row379x797l110988))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x797l111988)
 (WideRows.Chain.leaf row379x797l112988))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x797l113988)
 (WideRows.Chain.leaf row379x797l114988))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x797l115988)
 (WideRows.Chain.leaf row379x797l116988)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x797l117988)
 (WideRows.Chain.leaf row379x797l118988))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x797l119988)
 (WideRows.Chain.leaf row379x797l120988)))))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x797l121988)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x797l122988)
 (WideRows.Chain.leaf row379x797l123988)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x797l124988)
 (WideRows.Chain.leaf row379x797l125988))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x797l126988)
 (WideRows.Chain.leaf row379x797l127988))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x797l128988)
 (WideRows.Chain.leaf row379x797l129988))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x797l130988)
 (WideRows.Chain.leaf row379x797l131988)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x797l132988)
 (WideRows.Chain.leaf row379x797l133988))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x797l134988)
 (WideRows.Chain.leaf row379x797l135988)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x797l136988)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x797l137988)
 (WideRows.Chain.leaf row379x797l138988)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x797l139988)
 (WideRows.Chain.leaf row379x797l140988))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x797l141988)
 (WideRows.Chain.leaf row379x797l142988))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x797l143988)
 (WideRows.Chain.leaf row379x797l144988))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x797l145988)
 (WideRows.Chain.leaf row379x797l146988)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x797l147988)
 (WideRows.Chain.leaf row379x797l148988))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x797l149988)
 (WideRows.Chain.leaf row379x797l150988))))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x797l151988)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x797l152988)
 (WideRows.Chain.leaf row379x797l153988)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x797l154988)
 (WideRows.Chain.leaf row379x797l155988))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x797l156988)
 (WideRows.Chain.leaf row379x797l157988))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x797l158988)
 (WideRows.Chain.leaf row379x797l159988))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x797l160988)
 (WideRows.Chain.leaf row379x797l161988)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x797l162988)
 (WideRows.Chain.leaf row379x797l163988))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x797l164988)
 (WideRows.Chain.leaf row379x797l165988)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x797l166988)
 (WideRows.Chain.leaf row379x797l167988))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x797l168988)
 (WideRows.Chain.leaf row379x797l169988)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x797l170988)
 (WideRows.Chain.leaf row379x797l171988))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x797l172988)
 (WideRows.Chain.leaf row379x797l173988))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x797l174988)
 (WideRows.Chain.leaf row379x797l175988))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x797l176988)
 (WideRows.Chain.leaf row379x797l177988)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x797l178988)
 (WideRows.Chain.leaf row379x797l179988))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x797l180988)
 (WideRows.Chain.leaf row379x797l181988))))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece798 : Span 17 379 798 809 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece809 : Span 17 379 809 810 :=
  Span.wide (t:=78188544) (p:=26061935) (a:=28547) (b:=85640) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x809l28547)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x809l29547)
 (WideRows.Chain.leaf row379x809l30547)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x809l31547)
 (WideRows.Chain.leaf row379x809l32547))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x809l33547)
 (WideRows.Chain.leaf row379x809l34547))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x809l35547)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x809l36547)
 (WideRows.Chain.leaf row379x809l37547)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x809l38547)
 (WideRows.Chain.leaf row379x809l39547))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x809l40547)
 (WideRows.Chain.leaf row379x809l41547)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x809l42547)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x809l43547)
 (WideRows.Chain.leaf row379x809l44547)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x809l45547)
 (WideRows.Chain.leaf row379x809l46547))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x809l47547)
 (WideRows.Chain.leaf row379x809l48547))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x809l49547)
 (WideRows.Chain.leaf row379x809l50547))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x809l51547)
 (WideRows.Chain.leaf row379x809l52547)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x809l53547)
 (WideRows.Chain.leaf row379x809l54547))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x809l55547)
 (WideRows.Chain.leaf row379x809l56547))))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x809l57547)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x809l58547)
 (WideRows.Chain.leaf row379x809l59547)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x809l60547)
 (WideRows.Chain.leaf row379x809l61547))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x809l62547)
 (WideRows.Chain.leaf row379x809l63547))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x809l64547)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x809l65547)
 (WideRows.Chain.leaf row379x809l66547)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x809l67547)
 (WideRows.Chain.leaf row379x809l68547))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x809l69547)
 (WideRows.Chain.leaf row379x809l70547)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x809l71547)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x809l72547)
 (WideRows.Chain.leaf row379x809l73547)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x809l74547)
 (WideRows.Chain.leaf row379x809l75547))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x809l76547)
 (WideRows.Chain.leaf row379x809l77547))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x809l78547)
 (WideRows.Chain.leaf row379x809l79547))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x809l80547)
 (WideRows.Chain.leaf row379x809l81547)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x809l82547)
 (WideRows.Chain.leaf row379x809l83547))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x809l84547)
 (WideRows.Chain.leaf row379x809l85547)))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece810 : Span 17 379 810 823 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece823 : Span 17 379 823 824 :=
  Span.wide (t:=79543296) (p:=26512945) (a:=17831) (b:=53493) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x823l17831)
 (WideRows.Chain.leaf row379x823l18831))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x823l19831)
 (WideRows.Chain.leaf row379x823l20831)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x823l21831)
 (WideRows.Chain.leaf row379x823l22831))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x823l23831)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x823l24831)
 (WideRows.Chain.leaf row379x823l25831)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x823l26831)
 (WideRows.Chain.leaf row379x823l27831))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x823l28831)
 (WideRows.Chain.leaf row379x823l29831)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x823l30831)
 (WideRows.Chain.leaf row379x823l31831))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x823l32831)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x823l33831)
 (WideRows.Chain.leaf row379x823l34831))))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x823l35831)
 (WideRows.Chain.leaf row379x823l36831))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x823l37831)
 (WideRows.Chain.leaf row379x823l38831)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x823l39831)
 (WideRows.Chain.leaf row379x823l40831))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x823l41831)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x823l42831)
 (WideRows.Chain.leaf row379x823l43831)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x823l44831)
 (WideRows.Chain.leaf row379x823l45831))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x823l46831)
 (WideRows.Chain.leaf row379x823l47831)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x823l48831)
 (WideRows.Chain.leaf row379x823l49831))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x823l50831)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x823l51831)
 (WideRows.Chain.leaf row379x823l52831)))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece824 : Span 17 379 824 827 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece827 : Span 17 379 827 828 :=
  Span.wide (t:=79930368) (p:=26641805) (a:=16138) (b:=48414) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x827l16138)
 (WideRows.Chain.leaf row379x827l17138))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x827l18138)
 (WideRows.Chain.leaf row379x827l19138)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x827l20138)
 (WideRows.Chain.leaf row379x827l21138))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x827l22138)
 (WideRows.Chain.leaf row379x827l23138))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x827l24138)
 (WideRows.Chain.leaf row379x827l25138))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x827l26138)
 (WideRows.Chain.leaf row379x827l27138)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x827l28138)
 (WideRows.Chain.leaf row379x827l29138))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x827l30138)
 (WideRows.Chain.leaf row379x827l31138)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x827l32138)
 (WideRows.Chain.leaf row379x827l33138))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x827l34138)
 (WideRows.Chain.leaf row379x827l35138)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x827l36138)
 (WideRows.Chain.leaf row379x827l37138))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x827l38138)
 (WideRows.Chain.leaf row379x827l39138))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x827l40138)
 (WideRows.Chain.leaf row379x827l41138))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x827l42138)
 (WideRows.Chain.leaf row379x827l43138)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x827l44138)
 (WideRows.Chain.leaf row379x827l45138))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x827l46138)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x827l47138)
 (WideRows.Chain.leaf row379x827l48138)))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece828 : Span 17 379 828 829 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece829 : Span 17 379 829 830 :=
  Span.wide (t:=80123904) (p:=26706235) (a:=15412) (b:=46235) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x829l15412)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x829l16412)
 (WideRows.Chain.leaf row379x829l17412)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x829l18412)
 (WideRows.Chain.leaf row379x829l19412))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x829l20412)
 (WideRows.Chain.leaf row379x829l21412))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x829l22412)
 (WideRows.Chain.leaf row379x829l23412))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x829l24412)
 (WideRows.Chain.leaf row379x829l25412)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x829l26412)
 (WideRows.Chain.leaf row379x829l27412))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x829l28412)
 (WideRows.Chain.leaf row379x829l29412)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x829l30412)
 (WideRows.Chain.leaf row379x829l31412))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x829l32412)
 (WideRows.Chain.leaf row379x829l33412)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x829l34412)
 (WideRows.Chain.leaf row379x829l35412))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x829l36412)
 (WideRows.Chain.leaf row379x829l37412))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x829l38412)
 (WideRows.Chain.leaf row379x829l39412))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x829l40412)
 (WideRows.Chain.leaf row379x829l41412)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x829l42412)
 (WideRows.Chain.leaf row379x829l43412))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x829l44412)
 (WideRows.Chain.leaf row379x829l45412))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece830 : Span 17 379 830 839 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece839 : Span 17 379 839 840 :=
  Span.wide (t:=81091584) (p:=27028385) (a:=12614) (b:=37841) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x839l12614)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x839l13614)
 (WideRows.Chain.leaf row379x839l14614)))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x839l15614)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x839l16614)
 (WideRows.Chain.leaf row379x839l17614))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x839l18614)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x839l19614)
 (WideRows.Chain.leaf row379x839l20614)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x839l21614)
 (WideRows.Chain.leaf row379x839l22614))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x839l23614)
 (WideRows.Chain.leaf row379x839l24614)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x839l25614)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x839l26614)
 (WideRows.Chain.leaf row379x839l27614)))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x839l28614)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x839l29614)
 (WideRows.Chain.leaf row379x839l30614))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x839l31614)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x839l32614)
 (WideRows.Chain.leaf row379x839l33614)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x839l34614)
 (WideRows.Chain.leaf row379x839l35614))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x839l36614)
 (WideRows.Chain.leaf row379x839l37614))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece840 : Span 17 379 840 853 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece853 : Span 17 379 853 854 :=
  Span.wide (t:=82446336) (p:=27479395) (a:=10115) (b:=30345) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x853l10115)
 (WideRows.Chain.leaf row379x853l11115))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x853l12115)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x853l13115)
 (WideRows.Chain.leaf row379x853l14115))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x853l15115)
 (WideRows.Chain.leaf row379x853l16115))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x853l17115)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x853l18115)
 (WideRows.Chain.leaf row379x853l19115)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x853l20115)
 (WideRows.Chain.leaf row379x853l21115))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x853l22115)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x853l23115)
 (WideRows.Chain.leaf row379x853l24115))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x853l25115)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x853l26115)
 (WideRows.Chain.leaf row379x853l27115)))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x853l28115)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x853l29115)
 (WideRows.Chain.leaf row379x853l30115))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece854 : Span 17 379 854 857 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece857 : Span 17 379 857 858 :=
  Span.wide (t:=82833408) (p:=27608255) (a:=9584) (b:=28752) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x857l9584)
 (WideRows.Chain.leaf row379x857l10584))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x857l11584)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x857l12584)
 (WideRows.Chain.leaf row379x857l13584))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x857l14584)
 (WideRows.Chain.leaf row379x857l15584))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x857l16584)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x857l17584)
 (WideRows.Chain.leaf row379x857l18584)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x857l19584)
 (WideRows.Chain.leaf row379x857l20584))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x857l21584)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x857l22584)
 (WideRows.Chain.leaf row379x857l23584))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x857l24584)
 (WideRows.Chain.leaf row379x857l25584))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x857l26584)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x857l27584)
 (WideRows.Chain.leaf row379x857l28584))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece858 : Span 17 379 858 859 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece859 : Span 17 379 859 860 :=
  Span.wide (t:=83026944) (p:=27672685) (a:=9341) (b:=28022) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x859l9341)
 (WideRows.Chain.leaf row379x859l10341))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x859l11341)
 (WideRows.Chain.leaf row379x859l12341)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x859l13341)
 (WideRows.Chain.leaf row379x859l14341))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x859l15341)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x859l16341)
 (WideRows.Chain.leaf row379x859l17341)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x859l18341)
 (WideRows.Chain.leaf row379x859l19341))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x859l20341)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x859l21341)
 (WideRows.Chain.leaf row379x859l22341))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x859l23341)
 (WideRows.Chain.leaf row379x859l24341))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x859l25341)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x859l26341)
 (WideRows.Chain.leaf row379x859l27341))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece860 : Span 17 379 860 863 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece863 : Span 17 379 863 864 :=
  Span.wide (t:=83414016) (p:=27801545) (a:=8892) (b:=26676) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x863l8892)
 (WideRows.Chain.leaf row379x863l9892))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x863l10892)
 (WideRows.Chain.leaf row379x863l11892)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x863l12892)
 (WideRows.Chain.leaf row379x863l13892))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x863l14892)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x863l15892)
 (WideRows.Chain.leaf row379x863l16892)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x863l17892)
 (WideRows.Chain.leaf row379x863l18892))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x863l19892)
 (WideRows.Chain.leaf row379x863l20892)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x863l21892)
 (WideRows.Chain.leaf row379x863l22892))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x863l23892)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x863l24892)
 (WideRows.Chain.leaf row379x863l25892))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece864 : Span 17 379 864 877 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece877 : Span 17 379 877 878 :=
  Span.wide (t:=84768768) (p:=28252555) (a:=7635) (b:=22905) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x877l7635)
 (WideRows.Chain.leaf row379x877l8635))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x877l9635)
 (WideRows.Chain.leaf row379x877l10635)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x877l11635)
 (WideRows.Chain.leaf row379x877l12635))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x877l13635)
 (WideRows.Chain.leaf row379x877l14635))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x877l15635)
 (WideRows.Chain.leaf row379x877l16635))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x877l17635)
 (WideRows.Chain.leaf row379x877l18635)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x877l19635)
 (WideRows.Chain.leaf row379x877l20635))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x877l21635)
 (WideRows.Chain.leaf row379x877l22635)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece878 : Span 17 379 878 883 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece883 : Span 17 379 883 884 :=
  Span.wide (t:=85349376) (p:=28445845) (a:=7208) (b:=21624) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x883l7208)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x883l8208)
 (WideRows.Chain.leaf row379x883l9208)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x883l10208)
 (WideRows.Chain.leaf row379x883l11208))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x883l12208)
 (WideRows.Chain.leaf row379x883l13208))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x883l14208)
 (WideRows.Chain.leaf row379x883l15208))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x883l16208)
 (WideRows.Chain.leaf row379x883l17208)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x883l18208)
 (WideRows.Chain.leaf row379x883l19208))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x883l20208)
 (WideRows.Chain.leaf row379x883l21208)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece884 : Span 17 379 884 887 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece887 : Span 17 379 887 888 :=
  Span.wide (t:=85736448) (p:=28574705) (a:=6952) (b:=20856) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x887l6952)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x887l7952)
 (WideRows.Chain.leaf row379x887l8952)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x887l9952)
 (WideRows.Chain.leaf row379x887l10952))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x887l11952)
 (WideRows.Chain.leaf row379x887l12952))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x887l13952)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x887l14952)
 (WideRows.Chain.leaf row379x887l15952)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x887l16952)
 (WideRows.Chain.leaf row379x887l17952))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x887l18952)
 (WideRows.Chain.leaf row379x887l19952)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece888 : Span 17 379 888 907 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece907 : Span 17 379 907 908 :=
  Span.wide (t:=87671808) (p:=29219005) (a:=5927) (b:=17780) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x907l5927)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x907l6927)
 (WideRows.Chain.leaf row379x907l7927)))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x907l8927)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x907l9927)
 (WideRows.Chain.leaf row379x907l10927))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x907l11927)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x907l12927)
 (WideRows.Chain.leaf row379x907l13927)))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x907l14927)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x907l15927)
 (WideRows.Chain.leaf row379x907l16927)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece908 : Span 17 379 908 929 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece929 : Span 17 379 929 930 :=
  Span.wide (t:=89800704) (p:=29927735) (a:=5132) (b:=15396) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x929l5132)
 (WideRows.Chain.leaf row379x929l6132))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x929l7132)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x929l8132)
 (WideRows.Chain.leaf row379x929l9132))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x929l10132)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x929l11132)
 (WideRows.Chain.leaf row379x929l12132)))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x929l13132)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x929l14132)
 (WideRows.Chain.leaf row379x929l15132)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece930 : Span 17 379 930 937 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece937 : Span 17 379 937 938 :=
  Span.wide (t:=90574848) (p:=30185455) (a:=4901) (b:=14702) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x937l4901)
 (WideRows.Chain.leaf row379x937l5901))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x937l6901)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x937l7901)
 (WideRows.Chain.leaf row379x937l8901))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x937l9901)
 (WideRows.Chain.leaf row379x937l10901))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x937l11901)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x937l12901)
 (WideRows.Chain.leaf row379x937l13901)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece938 : Span 17 379 938 947 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece947 : Span 17 379 947 948 :=
  Span.wide (t:=91542528) (p:=30507605) (a:=4644) (b:=13932) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x947l4644)
 (WideRows.Chain.leaf row379x947l5644))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x947l6644)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x947l7644)
 (WideRows.Chain.leaf row379x947l8644))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x947l9644)
 (WideRows.Chain.leaf row379x947l10644))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x947l11644)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x947l12644)
 (WideRows.Chain.leaf row379x947l13644)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece948 : Span 17 379 948 967 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece967 : Span 17 379 967 968 :=
  Span.wide (t:=93477888) (p:=31151905) (a:=4216) (b:=12648) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x967l4216)
 (WideRows.Chain.leaf row379x967l5216))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x967l6216)
 (WideRows.Chain.leaf row379x967l7216)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x967l8216)
 (WideRows.Chain.leaf row379x967l9216))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x967l10216)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x967l11216)
 (WideRows.Chain.leaf row379x967l12216)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece968 : Span 17 379 968 977 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece977 : Span 17 379 977 978 :=
  Span.wide (t:=94445568) (p:=31474055) (a:=4036) (b:=12107) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x977l4036)
 (WideRows.Chain.leaf row379x977l5036))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x977l6036)
 (WideRows.Chain.leaf row379x977l7036)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x977l8036)
 (WideRows.Chain.leaf row379x977l9036))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x977l10036)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x977l11036)
 (WideRows.Chain.leaf row379x977l12036)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece978 : Span 17 379 978 983 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece983 : Span 17 379 983 984 :=
  Span.wide (t:=95026176) (p:=31667345) (a:=3937) (b:=11809) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x983l3937)
 (WideRows.Chain.leaf row379x983l4937))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x983l5937)
 (WideRows.Chain.leaf row379x983l6937)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x983l7937)
 (WideRows.Chain.leaf row379x983l8937))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x983l9937)
 (WideRows.Chain.leaf row379x983l10937))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece984 : Span 17 379 984 997 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece997 : Span 17 379 997 998 :=
  Span.wide (t:=96380928) (p:=32118355) (a:=3727) (b:=11180) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x997l3727)
 (WideRows.Chain.leaf row379x997l4727))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x997l5727)
 (WideRows.Chain.leaf row379x997l6727)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x997l7727)
 (WideRows.Chain.leaf row379x997l8727))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x997l9727)
 (WideRows.Chain.leaf row379x997l10727))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece998 : Span 17 379 998 1009 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1009 : Span 17 379 1009 1010 :=
  Span.wide (t:=97542144) (p:=32504935) (a:=3568) (b:=10704) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1009l3568)
 (WideRows.Chain.leaf row379x1009l4568))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1009l5568)
 (WideRows.Chain.leaf row379x1009l6568)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1009l7568)
 (WideRows.Chain.leaf row379x1009l8568))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1009l9568)
 (WideRows.Chain.leaf row379x1009l10568))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1010 : Span 17 379 1010 1013 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1013 : Span 17 379 1013 1014 :=
  Span.wide (t:=97929216) (p:=32633795) (a:=3519) (b:=10557) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1013l3519)
 (WideRows.Chain.leaf row379x1013l4519))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1013l5519)
 (WideRows.Chain.leaf row379x1013l6519)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1013l7519)
 (WideRows.Chain.leaf row379x1013l8519))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1013l9519)
 (WideRows.Chain.leaf row379x1013l10519))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1014 : Span 17 379 1014 1019 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1019 : Span 17 379 1019 1020 :=
  Span.wide (t:=98509824) (p:=32827085) (a:=3449) (b:=10345) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1019l3449)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1019l4449)
 (WideRows.Chain.leaf row379x1019l5449)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1019l6449)
 (WideRows.Chain.leaf row379x1019l7449))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1019l8449)
 (WideRows.Chain.leaf row379x1019l9449))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1020 : Span 17 379 1020 1033 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1033 : Span 17 379 1033 1034 :=
  Span.wide (t:=99864576) (p:=33278095) (a:=3297) (b:=9891) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1033l3297)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1033l4297)
 (WideRows.Chain.leaf row379x1033l5297)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1033l6297)
 (WideRows.Chain.leaf row379x1033l7297))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1033l8297)
 (WideRows.Chain.leaf row379x1033l9297))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1034 : Span 17 379 1034 1039 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1039 : Span 17 379 1039 1040 :=
  Span.wide (t:=100445184) (p:=33471385) (a:=3238) (b:=9712) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1039l3238)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1039l4238)
 (WideRows.Chain.leaf row379x1039l5238)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1039l6238)
 (WideRows.Chain.leaf row379x1039l7238))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1039l8238)
 (WideRows.Chain.leaf row379x1039l9238))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1040 : Span 17 379 1040 1049 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1049 : Span 17 379 1049 1050 :=
  Span.wide (t:=101412864) (p:=33793535) (a:=3144) (b:=9432) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1049l3144)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1049l4144)
 (WideRows.Chain.leaf row379x1049l5144)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1049l6144)
 (WideRows.Chain.leaf row379x1049l7144))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1049l8144)
 (WideRows.Chain.leaf row379x1049l9144))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1050 : Span 17 379 1050 1063 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1063 : Span 17 379 1063 1064 :=
  Span.wide (t:=102767616) (p:=34244545) (a:=3025) (b:=9073) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1063l3025)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1063l4025)
 (WideRows.Chain.leaf row379x1063l5025)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1063l6025)
 (WideRows.Chain.leaf row379x1063l7025))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1063l8025)
 (WideRows.Chain.leaf row379x1063l9025))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1064 : Span 17 379 1064 1069 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1069 : Span 17 379 1069 1070 :=
  Span.wide (t:=103348224) (p:=34437835) (a:=2977) (b:=8931) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1069l2977)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1069l3977)
 (WideRows.Chain.leaf row379x1069l4977)))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1069l5977)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1069l6977)
 (WideRows.Chain.leaf row379x1069l7977))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1070 : Span 17 379 1070 1087 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1087 : Span 17 379 1087 1088 :=
  Span.wide (t:=105090048) (p:=35017705) (a:=2846) (b:=8537) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1087l2846)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1087l3846)
 (WideRows.Chain.leaf row379x1087l4846)))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1087l5846)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1087l6846)
 (WideRows.Chain.leaf row379x1087l7846))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1088 : Span 17 379 1088 1093 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1093 : Span 17 379 1093 1094 :=
  Span.wide (t:=105670656) (p:=35210995) (a:=2806) (b:=8416) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1093l2806)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1093l3806)
 (WideRows.Chain.leaf row379x1093l4806)))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1093l5806)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1093l6806)
 (WideRows.Chain.leaf row379x1093l7806))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1094 : Span 17 379 1094 1097 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1097 : Span 17 379 1097 1098 :=
  Span.wide (t:=106057728) (p:=35339855) (a:=2780) (b:=8338) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1097l2780)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1097l3780)
 (WideRows.Chain.leaf row379x1097l4780)))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1097l5780)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1097l6780)
 (WideRows.Chain.leaf row379x1097l7780))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1098 : Span 17 379 1098 1103 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1103 : Span 17 379 1103 1104 :=
  Span.wide (t:=106638336) (p:=35533145) (a:=2742) (b:=8224) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1103l2742)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1103l3742)
 (WideRows.Chain.leaf row379x1103l4742)))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1103l5742)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1103l6742)
 (WideRows.Chain.leaf row379x1103l7742))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1104 : Span 17 379 1104 1109 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1109 : Span 17 379 1109 1110 :=
  Span.wide (t:=107218944) (p:=35726435) (a:=2705) (b:=8115) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1109l2705)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1109l3705)
 (WideRows.Chain.leaf row379x1109l4705)))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1109l5705)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1109l6705)
 (WideRows.Chain.leaf row379x1109l7705))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1110 : Span 17 379 1110 1117 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1117 : Span 17 379 1117 1118 :=
  Span.wide (t:=107993088) (p:=35984155) (a:=2659) (b:=7976) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1117l2659)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1117l3659)
 (WideRows.Chain.leaf row379x1117l4659)))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1117l5659)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1117l6659)
 (WideRows.Chain.leaf row379x1117l7659))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1118 : Span 17 379 1118 1129 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1129 : Span 17 379 1129 1130 :=
  Span.wide (t:=109154304) (p:=36370735) (a:=2593) (b:=7779) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1129l2593)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1129l3593)
 (WideRows.Chain.leaf row379x1129l4593)))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1129l5593)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1129l6593)
 (WideRows.Chain.leaf row379x1129l7593))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1130 : Span 17 379 1130 1153 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1153 : Span 17 379 1153 1154 :=
  Span.wide (t:=111476736) (p:=37143895) (a:=2475) (b:=7424) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1153l2475)
 (WideRows.Chain.leaf row379x1153l3475))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1153l4475)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1153l5475)
 (WideRows.Chain.leaf row379x1153l6475))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1154 : Span 17 379 1154 1163 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1163 : Span 17 379 1163 1164 :=
  Span.wide (t:=112444416) (p:=37466045) (a:=2430) (b:=7289) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1163l2430)
 (WideRows.Chain.leaf row379x1163l3430))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1163l4430)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1163l5430)
 (WideRows.Chain.leaf row379x1163l6430))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1164 : Span 17 379 1164 1187 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1187 : Span 17 379 1187 1188 :=
  Span.wide (t:=114766848) (p:=38239205) (a:=2332) (b:=6994) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1187l2332)
 (WideRows.Chain.leaf row379x1187l3332))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1187l4332)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1187l5332)
 (WideRows.Chain.leaf row379x1187l6332))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1188 : Span 17 379 1188 1193 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1193 : Span 17 379 1193 1194 :=
  Span.wide (t:=115347456) (p:=38432495) (a:=2309) (b:=6925) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1193l2309)
 (WideRows.Chain.leaf row379x1193l3309))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1193l4309)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1193l5309)
 (WideRows.Chain.leaf row379x1193l6309))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1194 : Span 17 379 1194 1213 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1213 : Span 17 379 1213 1214 :=
  Span.wide (t:=117282816) (p:=39076795) (a:=2237) (b:=6711) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1213l2237)
 (WideRows.Chain.leaf row379x1213l3237))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1213l4237)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1213l5237)
 (WideRows.Chain.leaf row379x1213l6237))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1214 : Span 17 379 1214 1217 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1217 : Span 17 379 1217 1218 :=
  Span.wide (t:=117669888) (p:=39205655) (a:=2224) (b:=6671) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1217l2224)
 (WideRows.Chain.leaf row379x1217l3224))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1217l4224)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1217l5224)
 (WideRows.Chain.leaf row379x1217l6224))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1218 : Span 17 379 1218 1223 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1223 : Span 17 379 1223 1224 :=
  Span.wide (t:=118250496) (p:=39398945) (a:=2204) (b:=6611) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1223l2204)
 (WideRows.Chain.leaf row379x1223l3204))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1223l4204)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1223l5204)
 (WideRows.Chain.leaf row379x1223l6204))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1224 : Span 17 379 1224 1229 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1229 : Span 17 379 1229 1230 :=
  Span.wide (t:=118831104) (p:=39592235) (a:=2185) (b:=6554) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1229l2185)
 (WideRows.Chain.leaf row379x1229l3185))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1229l4185)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1229l5185)
 (WideRows.Chain.leaf row379x1229l6185))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1230 : Span 17 379 1230 1237 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1237 : Span 17 379 1237 1238 :=
  Span.wide (t:=119605248) (p:=39849955) (a:=2160) (b:=6479) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1237l2160)
 (WideRows.Chain.leaf row379x1237l3160))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1237l4160)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1237l5160)
 (WideRows.Chain.leaf row379x1237l6160))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1238 : Span 17 379 1238 1249 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1249 : Span 17 379 1249 1250 :=
  Span.wide (t:=120766464) (p:=40236535) (a:=2124) (b:=6372) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1249l2124)
 (WideRows.Chain.leaf row379x1249l3124))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1249l4124)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1249l5124)
 (WideRows.Chain.leaf row379x1249l6124))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1250 : Span 17 379 1250 1277 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1277 : Span 17 379 1277 1278 :=
  Span.wide (t:=123475968) (p:=41138555) (a:=2048) (b:=6143) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1277l2048)
 (WideRows.Chain.leaf row379x1277l3048))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1277l4048)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1277l5048)
 (WideRows.Chain.leaf row379x1277l6048))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1278 : Span 17 379 1278 1279 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1279 : Span 17 379 1279 1280 :=
  Span.wide (t:=123669504) (p:=41202985) (a:=2043) (b:=6128) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1279l2043)
 (WideRows.Chain.leaf row379x1279l3043))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1279l4043)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1279l5043)
 (WideRows.Chain.leaf row379x1279l6043))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1280 : Span 17 379 1280 1283 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1283 : Span 17 379 1283 1284 :=
  Span.wide (t:=124056576) (p:=41331845) (a:=2033) (b:=6098) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1283l2033)
 (WideRows.Chain.leaf row379x1283l3033))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1283l4033)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1283l5033)
 (WideRows.Chain.leaf row379x1283l6033))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1284 : Span 17 379 1284 1289 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1289 : Span 17 379 1289 1290 :=
  Span.wide (t:=124637184) (p:=41525135) (a:=2018) (b:=6053) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1289l2018)
 (WideRows.Chain.leaf row379x1289l3018))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1289l4018)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1289l5018)
 (WideRows.Chain.leaf row379x1289l6018))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1290 : Span 17 379 1290 1297 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1297 : Span 17 379 1297 1298 :=
  Span.wide (t:=125411328) (p:=41782855) (a:=1999) (b:=5995) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1297l1999)
 (WideRows.Chain.leaf row379x1297l2999))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1297l3999)
 (WideRows.Chain.leaf row379x1297l4999)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1298 : Span 17 379 1298 1303 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1303 : Span 17 379 1303 1304 :=
  Span.wide (t:=125991936) (p:=41976145) (a:=1985) (b:=5953) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1303l1985)
 (WideRows.Chain.leaf row379x1303l2985))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1303l3985)
 (WideRows.Chain.leaf row379x1303l4985)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1304 : Span 17 379 1304 1307 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1307 : Span 17 379 1307 1308 :=
  Span.wide (t:=126379008) (p:=42105005) (a:=1975) (b:=5925) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1307l1975)
 (WideRows.Chain.leaf row379x1307l2975))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1307l3975)
 (WideRows.Chain.leaf row379x1307l4975)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1308 : Span 17 379 1308 1319 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1319 : Span 17 379 1319 1320 :=
  Span.wide (t:=127540224) (p:=42491585) (a:=1949) (b:=5845) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1319l1949)
 (WideRows.Chain.leaf row379x1319l2949))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1319l3949)
 (WideRows.Chain.leaf row379x1319l4949)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1320 : Span 17 379 1320 1367 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1367 : Span 17 379 1367 1368 :=
  Span.wide (t:=132185088) (p:=44037905) (a:=1853) (b:=5557) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1367l1853)
 (WideRows.Chain.leaf row379x1367l2853))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1367l3853)
 (WideRows.Chain.leaf row379x1367l4853)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1368 : Span 17 379 1368 1373 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1373 : Span 17 379 1373 1374 :=
  Span.wide (t:=132765696) (p:=44231195) (a:=1842) (b:=5524) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1373l1842)
 (WideRows.Chain.leaf row379x1373l2842))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1373l3842)
 (WideRows.Chain.leaf row379x1373l4842)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1374 : Span 17 379 1374 1399 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1399 : Span 17 379 1399 1400 :=
  Span.wide (t:=135281664) (p:=45068785) (a:=1797) (b:=5390) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1399l1797)
 (WideRows.Chain.leaf row379x1399l2797))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1399l3797)
 (WideRows.Chain.leaf row379x1399l4797)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1400 : Span 17 379 1400 1409 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1409 : Span 17 379 1409 1410 :=
  Span.wide (t:=136249344) (p:=45390935) (a:=1781) (b:=5341) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1409l1781)
 (WideRows.Chain.leaf row379x1409l2781))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1409l3781)
 (WideRows.Chain.leaf row379x1409l4781)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1410 : Span 17 379 1410 1423 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1423 : Span 17 379 1423 1424 :=
  Span.wide (t:=137604096) (p:=45841945) (a:=1759) (b:=5275) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1423l1759)
 (WideRows.Chain.leaf row379x1423l2759))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1423l3759)
 (WideRows.Chain.leaf row379x1423l4759)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1424 : Span 17 379 1424 1427 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1427 : Span 17 379 1427 1428 :=
  Span.wide (t:=137991168) (p:=45970805) (a:=1753) (b:=5257) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1427l1753)
 (WideRows.Chain.leaf row379x1427l2753))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1427l3753)
 (WideRows.Chain.leaf row379x1427l4753)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1428 : Span 17 379 1428 1433 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1433 : Span 17 379 1433 1434 :=
  Span.wide (t:=138571776) (p:=46164095) (a:=1744) (b:=5230) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1433l1744)
 (WideRows.Chain.leaf row379x1433l2744))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1433l3744)
 (WideRows.Chain.leaf row379x1433l4744)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1434 : Span 17 379 1434 1439 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1439 : Span 17 379 1439 1440 :=
  Span.wide (t:=139152384) (p:=46357385) (a:=1735) (b:=5204) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1439l1735)
 (WideRows.Chain.leaf row379x1439l2735))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1439l3735)
 (WideRows.Chain.leaf row379x1439l4735)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1440 : Span 17 379 1440 1447 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1447 : Span 17 379 1447 1448 :=
  Span.wide (t:=139926528) (p:=46615105) (a:=1723) (b:=5169) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1447l1723)
 (WideRows.Chain.leaf row379x1447l2723))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1447l3723)
 (WideRows.Chain.leaf row379x1447l4723)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1448 : Span 17 379 1448 1453 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1453 : Span 17 379 1453 1454 :=
  Span.wide (t:=140507136) (p:=46808395) (a:=1715) (b:=5144) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1453l1715)
 (WideRows.Chain.leaf row379x1453l2715))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1453l3715)
 (WideRows.Chain.leaf row379x1453l4715)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1454 : Span 17 379 1454 1459 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1459 : Span 17 379 1459 1460 :=
  Span.wide (t:=141087744) (p:=47001685) (a:=1707) (b:=5119) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1459l1707)
 (WideRows.Chain.leaf row379x1459l2707))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1459l3707)
 (WideRows.Chain.leaf row379x1459l4707)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1460 : Span 17 379 1460 1483 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1483 : Span 17 379 1483 1484 :=
  Span.wide (t:=143410176) (p:=47774845) (a:=1675) (b:=5024) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1483l1675)
 (WideRows.Chain.leaf row379x1483l2675))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1483l3675)
 (WideRows.Chain.leaf row379x1483l4675)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1484 : Span 17 379 1484 1487 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1487 : Span 17 379 1487 1488 :=
  Span.wide (t:=143797248) (p:=47903705) (a:=1670) (b:=5009) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1487l1670)
 (WideRows.Chain.leaf row379x1487l2670))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1487l3670)
 (WideRows.Chain.leaf row379x1487l4670)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1488 : Span 17 379 1488 1489 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1489 : Span 17 379 1489 1490 :=
  Span.wide (t:=143990784) (p:=47968135) (a:=1667) (b:=5001) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1489l1667)
 (WideRows.Chain.leaf row379x1489l2667))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1489l3667)
 (WideRows.Chain.leaf row379x1489l4667)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1490 : Span 17 379 1490 1493 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1493 : Span 17 379 1493 1494 :=
  Span.wide (t:=144377856) (p:=48096995) (a:=1662) (b:=4986) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1493l1662)
 (WideRows.Chain.leaf row379x1493l2662))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1493l3662)
 (WideRows.Chain.leaf row379x1493l4662)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1494 : Span 17 379 1494 1499 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1499 : Span 17 379 1499 1500 :=
  Span.wide (t:=144958464) (p:=48290285) (a:=1655) (b:=4964) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1499l1655)
 (WideRows.Chain.leaf row379x1499l2655))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1499l3655)
 (WideRows.Chain.leaf row379x1499l4655)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1500 : Span 17 379 1500 1523 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1523 : Span 17 379 1523 1524 :=
  Span.wide (t:=147280896) (p:=49063445) (a:=1627) (b:=4879) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1523l1627)
 (WideRows.Chain.leaf row379x1523l2627))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1523l3627)
 (WideRows.Chain.leaf row379x1523l4627)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1524 : Span 17 379 1524 1543 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1543 : Span 17 379 1543 1544 :=
  Span.wide (t:=149216256) (p:=49707745) (a:=1605) (b:=4813) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1543l1605)
 (WideRows.Chain.leaf row379x1543l2605))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1543l3605)
 (WideRows.Chain.leaf row379x1543l4605)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1544 : Span 17 379 1544 1549 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1549 : Span 17 379 1549 1550 :=
  Span.wide (t:=149796864) (p:=49901035) (a:=1598) (b:=4794) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1549l1598)
 (WideRows.Chain.leaf row379x1549l2598))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1549l3598)
 (WideRows.Chain.leaf row379x1549l4598)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1550 : Span 17 379 1550 1553 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1553 : Span 17 379 1553 1554 :=
  Span.wide (t:=150183936) (p:=50029895) (a:=1594) (b:=4781) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1553l1594)
 (WideRows.Chain.leaf row379x1553l2594))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1553l3594)
 (WideRows.Chain.leaf row379x1553l4594)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1554 : Span 17 379 1554 1559 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1559 : Span 17 379 1559 1560 :=
  Span.wide (t:=150764544) (p:=50223185) (a:=1588) (b:=4762) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1559l1588)
 (WideRows.Chain.leaf row379x1559l2588))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1559l3588)
 (WideRows.Chain.leaf row379x1559l4588)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1560 : Span 17 379 1560 1567 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1567 : Span 17 379 1567 1568 :=
  Span.wide (t:=151538688) (p:=50480905) (a:=1579) (b:=4737) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1567l1579)
 (WideRows.Chain.leaf row379x1567l2579))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1567l3579)
 (WideRows.Chain.leaf row379x1567l4579)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1568 : Span 17 379 1568 1579 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1579 : Span 17 379 1579 1580 :=
  Span.wide (t:=152699904) (p:=50867485) (a:=1580) (b:=4701) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1579l1580)
 (WideRows.Chain.leaf row379x1579l2580))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1579l3580)
 (WideRows.Chain.leaf row379x1579l4580)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1580 : Span 17 379 1580 1583 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1583 : Span 17 379 1583 1584 :=
  Span.wide (t:=153086976) (p:=50996345) (a:=1584) (b:=4690) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1583l1584)
 (WideRows.Chain.leaf row379x1583l2584))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1583l3584)
 (WideRows.Chain.leaf row379x1583l4584)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1584 : Span 17 379 1584 1597 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1597 : Span 17 379 1597 1598 :=
  Span.wide (t:=154441728) (p:=51447355) (a:=1598) (b:=4649) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1597l1598)
 (WideRows.Chain.leaf row379x1597l2598))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1597l3598)
 (WideRows.Chain.leaf row379x1597l4598)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1598 : Span 17 379 1598 1607 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1607 : Span 17 379 1607 1608 :=
  Span.wide (t:=155409408) (p:=51769505) (a:=1608) (b:=4622) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1607l1608)
 (WideRows.Chain.leaf row379x1607l2608))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1607l3608)
 (WideRows.Chain.leaf row379x1607l4608)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1608 : Span 17 379 1608 1609 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1609 : Span 17 379 1609 1610 :=
  Span.wide (t:=155602944) (p:=51833935) (a:=1610) (b:=4616) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row379x1609l1610)
 (WideRows.Chain.leaf row379x1609l2610))
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1609l3610)
 (WideRows.Chain.leaf row379x1609l4610)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1610 : Span 17 379 1610 1613 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1613 : Span 17 379 1613 1614 :=
  Span.wide (t:=155990016) (p:=51962795) (a:=1614) (b:=4605) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x1613l1614)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1613l2614)
 (WideRows.Chain.leaf row379x1613l3614)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1614 : Span 17 379 1614 1619 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1619 : Span 17 379 1619 1620 :=
  Span.wide (t:=156570624) (p:=52156085) (a:=1620) (b:=4589) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x1619l1620)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1619l2620)
 (WideRows.Chain.leaf row379x1619l3620)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1620 : Span 17 379 1620 1627 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1627 : Span 17 379 1627 1628 :=
  Span.wide (t:=157344768) (p:=52413805) (a:=1628) (b:=4568) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x1627l1628)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1627l2628)
 (WideRows.Chain.leaf row379x1627l3628)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1628 : Span 17 379 1628 1637 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1637 : Span 17 379 1637 1638 :=
  Span.wide (t:=158312448) (p:=52735955) (a:=1638) (b:=4542) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x1637l1638)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1637l2638)
 (WideRows.Chain.leaf row379x1637l3638)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1638 : Span 17 379 1638 1657 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1657 : Span 17 379 1657 1658 :=
  Span.wide (t:=160247808) (p:=53380255) (a:=1658) (b:=4492) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x1657l1658)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1657l2658)
 (WideRows.Chain.leaf row379x1657l3658)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1658 : Span 17 379 1658 1663 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1663 : Span 17 379 1663 1664 :=
  Span.wide (t:=160828416) (p:=53573545) (a:=1664) (b:=4477) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x1663l1664)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1663l2664)
 (WideRows.Chain.leaf row379x1663l3664)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1664 : Span 17 379 1664 1669 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1669 : Span 17 379 1669 1670 :=
  Span.wide (t:=161409024) (p:=53766835) (a:=1670) (b:=4463) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x1669l1670)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1669l2670)
 (WideRows.Chain.leaf row379x1669l3670)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1670 : Span 17 379 1670 1693 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1693 : Span 17 379 1693 1694 :=
  Span.wide (t:=163731456) (p:=54539995) (a:=1694) (b:=4407) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x1693l1694)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1693l2694)
 (WideRows.Chain.leaf row379x1693l3694)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1694 : Span 17 379 1694 1697 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1697 : Span 17 379 1697 1698 :=
  Span.wide (t:=164118528) (p:=54668855) (a:=1698) (b:=4398) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x1697l1698)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1697l2698)
 (WideRows.Chain.leaf row379x1697l3698)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1698 : Span 17 379 1698 1699 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1699 : Span 17 379 1699 1700 :=
  Span.wide (t:=164312064) (p:=54733285) (a:=1700) (b:=4394) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x1699l1700)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1699l2700)
 (WideRows.Chain.leaf row379x1699l3700)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1700 : Span 17 379 1700 1709 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1709 : Span 17 379 1709 1710 :=
  Span.wide (t:=165279744) (p:=55055435) (a:=1710) (b:=4371) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x1709l1710)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1709l2710)
 (WideRows.Chain.leaf row379x1709l3710)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1710 : Span 17 379 1710 1723 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1723 : Span 17 379 1723 1724 :=
  Span.wide (t:=166634496) (p:=55506445) (a:=1724) (b:=4341) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x1723l1724)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1723l2724)
 (WideRows.Chain.leaf row379x1723l3724)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1724 : Span 17 379 1724 1733 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1733 : Span 17 379 1733 1734 :=
  Span.wide (t:=167602176) (p:=55828595) (a:=1734) (b:=4320) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x1733l1734)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1733l2734)
 (WideRows.Chain.leaf row379x1733l3734)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1734 : Span 17 379 1734 1747 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1747 : Span 17 379 1747 1748 :=
  Span.wide (t:=168956928) (p:=56279605) (a:=1748) (b:=4292) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x1747l1748)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1747l2748)
 (WideRows.Chain.leaf row379x1747l3748)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1748 : Span 17 379 1748 1753 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1753 : Span 17 379 1753 1754 :=
  Span.wide (t:=169537536) (p:=56472895) (a:=1754) (b:=4280) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x1753l1754)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1753l2754)
 (WideRows.Chain.leaf row379x1753l3754)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1754 : Span 17 379 1754 1759 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1759 : Span 17 379 1759 1760 :=
  Span.wide (t:=170118144) (p:=56666185) (a:=1760) (b:=4268) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x1759l1760)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1759l2760)
 (WideRows.Chain.leaf row379x1759l3760)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1760 : Span 17 379 1760 1777 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1777 : Span 17 379 1777 1778 :=
  Span.wide (t:=171859968) (p:=57246055) (a:=1778) (b:=4233) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x1777l1778)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1777l2778)
 (WideRows.Chain.leaf row379x1777l3778)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1778 : Span 17 379 1778 1783 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1783 : Span 17 379 1783 1784 :=
  Span.wide (t:=172440576) (p:=57439345) (a:=1784) (b:=4222) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x1783l1784)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1783l2784)
 (WideRows.Chain.leaf row379x1783l3784)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1784 : Span 17 379 1784 1787 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1787 : Span 17 379 1787 1788 :=
  Span.wide (t:=172827648) (p:=57568205) (a:=1788) (b:=4215) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x1787l1788)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1787l2788)
 (WideRows.Chain.leaf row379x1787l3788)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1788 : Span 17 379 1788 1789 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1789 : Span 17 379 1789 1790 :=
  Span.wide (t:=173021184) (p:=57632635) (a:=1790) (b:=4211) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x1789l1790)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1789l2790)
 (WideRows.Chain.leaf row379x1789l3790)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1790 : Span 17 379 1790 1823 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1823 : Span 17 379 1823 1824 :=
  Span.wide (t:=176311296) (p:=58727945) (a:=1824) (b:=4150) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x1823l1824)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1823l2824)
 (WideRows.Chain.leaf row379x1823l3824)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1824 : Span 17 379 1824 1847 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1847 : Span 17 379 1847 1848 :=
  Span.wide (t:=178633728) (p:=59501105) (a:=1848) (b:=4110) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x1847l1848)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1847l2848)
 (WideRows.Chain.leaf row379x1847l3848)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1848 : Span 17 379 1848 1867 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1867 : Span 17 379 1867 1868 :=
  Span.wide (t:=180569088) (p:=60145405) (a:=1868) (b:=4077) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x1867l1868)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1867l2868)
 (WideRows.Chain.leaf row379x1867l3868)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1868 : Span 17 379 1868 1873 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1873 : Span 17 379 1873 1874 :=
  Span.wide (t:=181149696) (p:=60338695) (a:=1874) (b:=4068) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x1873l1874)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1873l2874)
 (WideRows.Chain.leaf row379x1873l3874)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1874 : Span 17 379 1874 1877 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1877 : Span 17 379 1877 1878 :=
  Span.wide (t:=181536768) (p:=60467555) (a:=1878) (b:=4062) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x1877l1878)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1877l2878)
 (WideRows.Chain.leaf row379x1877l3878)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1878 : Span 17 379 1878 1879 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1879 : Span 17 379 1879 1880 :=
  Span.wide (t:=181730304) (p:=60531985) (a:=1880) (b:=4059) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x1879l1880)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1879l2880)
 (WideRows.Chain.leaf row379x1879l3880)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1880 : Span 17 379 1880 1889 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1889 : Span 17 379 1889 1890 :=
  Span.wide (t:=182697984) (p:=60854135) (a:=1890) (b:=4043) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x1889l1890)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1889l2890)
 (WideRows.Chain.leaf row379x1889l3890)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1890 : Span 17 379 1890 1907 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1907 : Span 17 379 1907 1908 :=
  Span.wide (t:=184439808) (p:=61434005) (a:=1908) (b:=4016) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x1907l1908)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1907l2908)
 (WideRows.Chain.leaf row379x1907l3908)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1908 : Span 17 379 1908 1913 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1913 : Span 17 379 1913 1914 :=
  Span.wide (t:=185020416) (p:=61627295) (a:=1914) (b:=4007) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x1913l1914)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1913l2914)
 (WideRows.Chain.leaf row379x1913l3914)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1914 : Span 17 379 1914 1933 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1933 : Span 17 379 1933 1934 :=
  Span.wide (t:=186955776) (p:=62271595) (a:=1934) (b:=3979) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x1933l1934)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1933l2934)
 (WideRows.Chain.leaf row379x1933l3934)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1934 : Span 17 379 1934 1949 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1949 : Span 17 379 1949 1950 :=
  Span.wide (t:=188504064) (p:=62787035) (a:=1950) (b:=3956) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x1949l1950)
 (WideRows.Chain.join (WideRows.Chain.leaf row379x1949l2950)
 (WideRows.Chain.leaf row379x1949l3950)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1950 : Span 17 379 1950 1979 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1979 : Span 17 379 1979 1980 :=
  Span.wide (t:=191407104) (p:=63753485) (a:=1980) (b:=3916) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x1979l1980)
 (WideRows.Chain.leaf row379x1979l2980))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1980 : Span 17 379 1980 1987 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1987 : Span 17 379 1987 1988 :=
  Span.wide (t:=192181248) (p:=64011205) (a:=1988) (b:=3906) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x1987l1988)
 (WideRows.Chain.leaf row379x1987l2988))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1988 : Span 17 379 1988 1993 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1993 : Span 17 379 1993 1994 :=
  Span.wide (t:=192761856) (p:=64204495) (a:=1994) (b:=3898) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x1993l1994)
 (WideRows.Chain.leaf row379x1993l2994))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1994 : Span 17 379 1994 1997 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1997 : Span 17 379 1997 1998 :=
  Span.wide (t:=193148928) (p:=64333355) (a:=1998) (b:=3893) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x1997l1998)
 (WideRows.Chain.leaf row379x1997l2998))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1998 : Span 17 379 1998 1999 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece1999 : Span 17 379 1999 2000 :=
  Span.wide (t:=193342464) (p:=64397785) (a:=2000) (b:=3890) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x1999l2000)
 (WideRows.Chain.leaf row379x1999l3000))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2000 : Span 17 379 2000 2003 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2003 : Span 17 379 2003 2004 :=
  Span.wide (t:=193729536) (p:=64526645) (a:=2004) (b:=3885) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x2003l2004)
 (WideRows.Chain.leaf row379x2003l3004))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2004 : Span 17 379 2004 2017 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2017 : Span 17 379 2017 2018 :=
  Span.wide (t:=195084288) (p:=64977655) (a:=2018) (b:=3868) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x2017l2018)
 (WideRows.Chain.leaf row379x2017l3018))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2018 : Span 17 379 2018 2027 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2027 : Span 17 379 2027 2028 :=
  Span.wide (t:=196051968) (p:=65299805) (a:=2028) (b:=3856) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x2027l2028)
 (WideRows.Chain.leaf row379x2027l3028))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2028 : Span 17 379 2028 2029 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2029 : Span 17 379 2029 2030 :=
  Span.wide (t:=196245504) (p:=65364235) (a:=2030) (b:=3854) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x2029l2030)
 (WideRows.Chain.leaf row379x2029l3030))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2030 : Span 17 379 2030 2039 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2039 : Span 17 379 2039 2040 :=
  Span.wide (t:=197213184) (p:=65686385) (a:=2040) (b:=3842) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x2039l2040)
 (WideRows.Chain.leaf row379x2039l3040))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2040 : Span 17 379 2040 2053 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2053 : Span 17 379 2053 2054 :=
  Span.wide (t:=198567936) (p:=66137395) (a:=2054) (b:=3825) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x2053l2054)
 (WideRows.Chain.leaf row379x2053l3054))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2054 : Span 17 379 2054 2063 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2063 : Span 17 379 2063 2064 :=
  Span.wide (t:=199535616) (p:=66459545) (a:=2064) (b:=3814) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x2063l2064)
 (WideRows.Chain.leaf row379x2063l3064))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2064 : Span 17 379 2064 2069 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2069 : Span 17 379 2069 2070 :=
  Span.wide (t:=200116224) (p:=66652835) (a:=2070) (b:=3807) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x2069l2070)
 (WideRows.Chain.leaf row379x2069l3070))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2070 : Span 17 379 2070 2083 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2083 : Span 17 379 2083 2084 :=
  Span.wide (t:=201470976) (p:=67103845) (a:=2084) (b:=3791) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x2083l2084)
 (WideRows.Chain.leaf row379x2083l3084))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2084 : Span 17 379 2084 2087 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2087 : Span 17 379 2087 2088 :=
  Span.wide (t:=201858048) (p:=67232705) (a:=2088) (b:=3787) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x2087l2088)
 (WideRows.Chain.leaf row379x2087l3088))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2088 : Span 17 379 2088 2089 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2089 : Span 17 379 2089 2090 :=
  Span.wide (t:=202051584) (p:=67297135) (a:=2090) (b:=3785) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x2089l2090)
 (WideRows.Chain.leaf row379x2089l3090))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2090 : Span 17 379 2090 2099 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2099 : Span 17 379 2099 2100 :=
  Span.wide (t:=203019264) (p:=67619285) (a:=2100) (b:=3774) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x2099l2100)
 (WideRows.Chain.leaf row379x2099l3100))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2100 : Span 17 379 2100 2113 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2113 : Span 17 379 2113 2114 :=
  Span.wide (t:=204374016) (p:=68070295) (a:=2114) (b:=3759) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x2113l2114)
 (WideRows.Chain.leaf row379x2113l3114))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2114 : Span 17 379 2114 2129 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2129 : Span 17 379 2129 2130 :=
  Span.wide (t:=205922304) (p:=68585735) (a:=2130) (b:=3742) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x2129l2130)
 (WideRows.Chain.leaf row379x2129l3130))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2130 : Span 17 379 2130 2137 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2137 : Span 17 379 2137 2138 :=
  Span.wide (t:=206696448) (p:=68843455) (a:=2138) (b:=3734) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x2137l2138)
 (WideRows.Chain.leaf row379x2137l3138))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2138 : Span 17 379 2138 2153 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2153 : Span 17 379 2153 2154 :=
  Span.wide (t:=208244736) (p:=69358895) (a:=2154) (b:=3718) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x2153l2154)
 (WideRows.Chain.leaf row379x2153l3154))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2154 : Span 17 379 2154 2179 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2179 : Span 17 379 2179 2180 :=
  Span.wide (t:=210760704) (p:=70196485) (a:=2180) (b:=3693) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x2179l2180)
 (WideRows.Chain.leaf row379x2179l3180))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2180 : Span 17 379 2180 2203 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2203 : Span 17 379 2203 2204 :=
  Span.wide (t:=213083136) (p:=70969645) (a:=2204) (b:=3670) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x2203l2204)
 (WideRows.Chain.leaf row379x2203l3204))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2204 : Span 17 379 2204 2207 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2207 : Span 17 379 2207 2208 :=
  Span.wide (t:=213470208) (p:=71098505) (a:=2208) (b:=3666) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x2207l2208)
 (WideRows.Chain.leaf row379x2207l3208))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2208 : Span 17 379 2208 2213 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2213 : Span 17 379 2213 2214 :=
  Span.wide (t:=214050816) (p:=71291795) (a:=2214) (b:=3661) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x2213l2214)
 (WideRows.Chain.leaf row379x2213l3214))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2214 : Span 17 379 2214 2237 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2237 : Span 17 379 2237 2238 :=
  Span.wide (t:=216373248) (p:=72064955) (a:=2238) (b:=3639) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x2237l2238)
 (WideRows.Chain.leaf row379x2237l3238))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2238 : Span 17 379 2238 2239 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2239 : Span 17 379 2239 2240 :=
  Span.wide (t:=216566784) (p:=72129385) (a:=2240) (b:=3638) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x2239l2240)
 (WideRows.Chain.leaf row379x2239l3240))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2240 : Span 17 379 2240 2243 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2243 : Span 17 379 2243 2244 :=
  Span.wide (t:=216953856) (p:=72258245) (a:=2244) (b:=3634) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x2243l2244)
 (WideRows.Chain.leaf row379x2243l3244))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2244 : Span 17 379 2244 2267 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2267 : Span 17 379 2267 2268 :=
  Span.wide (t:=219276288) (p:=73031405) (a:=2268) (b:=3613) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x2267l2268)
 (WideRows.Chain.leaf row379x2267l3268))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2268 : Span 17 379 2268 2269 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2269 : Span 17 379 2269 2270 :=
  Span.wide (t:=219469824) (p:=73095835) (a:=2270) (b:=3612) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x2269l2270)
 (WideRows.Chain.leaf row379x2269l3270))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2270 : Span 17 379 2270 2273 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2273 : Span 17 379 2273 2274 :=
  Span.wide (t:=219856896) (p:=73224695) (a:=2274) (b:=3608) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x2273l2274)
 (WideRows.Chain.leaf row379x2273l3274))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2274 : Span 17 379 2274 2287 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2287 : Span 17 379 2287 2288 :=
  Span.wide (t:=221211648) (p:=73675705) (a:=2288) (b:=3597) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x2287l2288)
 (WideRows.Chain.leaf row379x2287l3288))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2288 : Span 17 379 2288 2293 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2293 : Span 17 379 2293 2294 :=
  Span.wide (t:=221792256) (p:=73868995) (a:=2294) (b:=3592) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x2293l2294)
 (WideRows.Chain.leaf row379x2293l3294))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2294 : Span 17 379 2294 2297 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2297 : Span 17 379 2297 2298 :=
  Span.wide (t:=222179328) (p:=73997855) (a:=2298) (b:=3589) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x2297l2298)
 (WideRows.Chain.leaf row379x2297l3298))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2298 : Span 17 379 2298 2309 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2309 : Span 17 379 2309 2310 :=
  Span.wide (t:=223340544) (p:=74384435) (a:=2310) (b:=3579) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x2309l2310)
 (WideRows.Chain.leaf row379x2309l3310))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2310 : Span 17 379 2310 2333 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2333 : Span 17 379 2333 2334 :=
  Span.wide (t:=225662976) (p:=75157595) (a:=2334) (b:=3560) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x2333l2334)
 (WideRows.Chain.leaf row379x2333l3334))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2334 : Span 17 379 2334 2339 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2339 : Span 17 379 2339 2340 :=
  Span.wide (t:=226243584) (p:=75350885) (a:=2340) (b:=3555) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x2339l2340)
 (WideRows.Chain.leaf row379x2339l3340))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2340 : Span 17 379 2340 2357 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2357 : Span 17 379 2357 2358 :=
  Span.wide (t:=227985408) (p:=75930755) (a:=2358) (b:=3542) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x2357l2358)
 (WideRows.Chain.leaf row379x2357l3358))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2358 : Span 17 379 2358 2377 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2377 : Span 17 379 2377 2378 :=
  Span.wide (t:=229920768) (p:=76575055) (a:=2378) (b:=3527) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x2377l2378)
 (WideRows.Chain.leaf row379x2377l3378))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2378 : Span 17 379 2378 2383 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2383 : Span 17 379 2383 2384 :=
  Span.wide (t:=230501376) (p:=76768345) (a:=2384) (b:=3522) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row379x2383l2384)
 (WideRows.Chain.leaf row379x2383l3384))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2384 : Span 17 379 2384 2388 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)

end Conjectures.OddPerfect.ZelinskyZ12Tail379Part788Part2388
