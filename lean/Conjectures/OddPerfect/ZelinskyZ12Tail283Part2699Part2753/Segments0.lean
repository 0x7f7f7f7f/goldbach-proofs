import Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.Arithmetic
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2699Part2753.Chunk2699At286012
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2699Part2753.Chunk2699At486012
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2699Part2753.Chunk2699At686012
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2699Part2753.Chunk2707At217784
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2699Part2753.Chunk2707At417784
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2699Part2753.Chunk2707At617784
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2699Part2753.Chunk2713At184877
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2699Part2753.Chunk2713At384877
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2699Part2753.Chunk2719At160703
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2699Part2753.Chunk2719At360703
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2699Part2753.Chunk2729At132086
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2699Part2753.Chunk2729At332086
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2699Part2753.Leaf86
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2699Part2753.Leaf87
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2699Part2753.Leaf88
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2699Part2753.Leaf89
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2699Part2753.Leaf90
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2699Part2753.Leaf91
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2699Part2753.Leaf92
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2699Part2753.Leaf93
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2699Part2753.Leaf94
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2699Part2753.Leaf95

namespace Conjectures.OddPerfect.ZelinskyZ12Tail283Part2699Part2753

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
theorem piece2699 : Span 17 283 2699 2700 :=
  Span.wide (t:=194774016) (p:=64924445) (a:=286012) (b:=858036) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join chain2699at286012
 (WideRows.Chain.join chain2699at486012
 chain2699at686012))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2700 : Span 17 283 2700 2707 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2707 : Span 17 283 2707 2708 :=
  Span.wide (t:=195351552) (p:=65116885) (a:=217784) (b:=653350) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join chain2707at217784
 (WideRows.Chain.join chain2707at417784
 chain2707at617784))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2708 : Span 17 283 2708 2713 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2713 : Span 17 283 2713 2714 :=
  Span.wide (t:=195784704) (p:=65261215) (a:=184877) (b:=554631) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join chain2713at184877
 chain2713at384877)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2714 : Span 17 283 2714 2719 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2719 : Span 17 283 2719 2720 :=
  Span.wide (t:=196217856) (p:=65405545) (a:=160703) (b:=482108) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join chain2719at160703
 chain2719at360703)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2720 : Span 17 283 2720 2729 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2729 : Span 17 283 2729 2730 :=
  Span.wide (t:=196939776) (p:=65646095) (a:=132086) (b:=396258) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join chain2729at132086
 chain2729at332086)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2730 : Span 17 283 2730 2749 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2749 : Span 17 283 2749 2750 :=
  Span.wide (t:=198383616) (p:=66127195) (a:=97678) (b:=293034) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l97678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l98678)
 (WideRows.Chain.leaf row283x2749l99678)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l100678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l101678)
 (WideRows.Chain.leaf row283x2749l102678))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l103678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l104678)
 (WideRows.Chain.leaf row283x2749l105678)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l106678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l107678)
 (WideRows.Chain.leaf row283x2749l108678)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l109678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l110678)
 (WideRows.Chain.leaf row283x2749l111678)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l112678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l113678)
 (WideRows.Chain.leaf row283x2749l114678))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l115678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l116678)
 (WideRows.Chain.leaf row283x2749l117678)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l118678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l119678)
 (WideRows.Chain.leaf row283x2749l120678))))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l121678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l122678)
 (WideRows.Chain.leaf row283x2749l123678)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l124678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l125678)
 (WideRows.Chain.leaf row283x2749l126678))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l127678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l128678)
 (WideRows.Chain.leaf row283x2749l129678)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l130678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l131678)
 (WideRows.Chain.leaf row283x2749l132678)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l133678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l134678)
 (WideRows.Chain.leaf row283x2749l135678)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l136678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l137678)
 (WideRows.Chain.leaf row283x2749l138678))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l139678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l140678)
 (WideRows.Chain.leaf row283x2749l141678)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l142678)
 (WideRows.Chain.leaf row283x2749l143678))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l144678)
 (WideRows.Chain.leaf row283x2749l145678)))))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l146678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l147678)
 (WideRows.Chain.leaf row283x2749l148678)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l149678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l150678)
 (WideRows.Chain.leaf row283x2749l151678))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l152678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l153678)
 (WideRows.Chain.leaf row283x2749l154678)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l155678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l156678)
 (WideRows.Chain.leaf row283x2749l157678)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l158678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l159678)
 (WideRows.Chain.leaf row283x2749l160678)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l161678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l162678)
 (WideRows.Chain.leaf row283x2749l163678))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l164678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l165678)
 (WideRows.Chain.leaf row283x2749l166678)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l167678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l168678)
 (WideRows.Chain.leaf row283x2749l169678))))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l170678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l171678)
 (WideRows.Chain.leaf row283x2749l172678)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l173678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l174678)
 (WideRows.Chain.leaf row283x2749l175678))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l176678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l177678)
 (WideRows.Chain.leaf row283x2749l178678)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l179678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l180678)
 (WideRows.Chain.leaf row283x2749l181678)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l182678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l183678)
 (WideRows.Chain.leaf row283x2749l184678)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l185678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l186678)
 (WideRows.Chain.leaf row283x2749l187678))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l188678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l189678)
 (WideRows.Chain.leaf row283x2749l190678)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l191678)
 (WideRows.Chain.leaf row283x2749l192678))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l193678)
 (WideRows.Chain.leaf row283x2749l194678))))))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l195678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l196678)
 (WideRows.Chain.leaf row283x2749l197678)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l198678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l199678)
 (WideRows.Chain.leaf row283x2749l200678))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l201678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l202678)
 (WideRows.Chain.leaf row283x2749l203678)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l204678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l205678)
 (WideRows.Chain.leaf row283x2749l206678)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l207678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l208678)
 (WideRows.Chain.leaf row283x2749l209678)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l210678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l211678)
 (WideRows.Chain.leaf row283x2749l212678))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l213678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l214678)
 (WideRows.Chain.leaf row283x2749l215678)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l216678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l217678)
 (WideRows.Chain.leaf row283x2749l218678))))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l219678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l220678)
 (WideRows.Chain.leaf row283x2749l221678)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l222678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l223678)
 (WideRows.Chain.leaf row283x2749l224678))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l225678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l226678)
 (WideRows.Chain.leaf row283x2749l227678)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l228678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l229678)
 (WideRows.Chain.leaf row283x2749l230678)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l231678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l232678)
 (WideRows.Chain.leaf row283x2749l233678)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l234678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l235678)
 (WideRows.Chain.leaf row283x2749l236678))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l237678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l238678)
 (WideRows.Chain.leaf row283x2749l239678)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l240678)
 (WideRows.Chain.leaf row283x2749l241678))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l242678)
 (WideRows.Chain.leaf row283x2749l243678)))))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l244678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l245678)
 (WideRows.Chain.leaf row283x2749l246678)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l247678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l248678)
 (WideRows.Chain.leaf row283x2749l249678))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l250678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l251678)
 (WideRows.Chain.leaf row283x2749l252678)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l253678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l254678)
 (WideRows.Chain.leaf row283x2749l255678)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l256678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l257678)
 (WideRows.Chain.leaf row283x2749l258678)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l259678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l260678)
 (WideRows.Chain.leaf row283x2749l261678))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l262678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l263678)
 (WideRows.Chain.leaf row283x2749l264678)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l265678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l266678)
 (WideRows.Chain.leaf row283x2749l267678))))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l268678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l269678)
 (WideRows.Chain.leaf row283x2749l270678)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l271678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l272678)
 (WideRows.Chain.leaf row283x2749l273678))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l274678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l275678)
 (WideRows.Chain.leaf row283x2749l276678)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l277678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l278678)
 (WideRows.Chain.leaf row283x2749l279678)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l280678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l281678)
 (WideRows.Chain.leaf row283x2749l282678)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l283678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l284678)
 (WideRows.Chain.leaf row283x2749l285678))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l286678)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l287678)
 (WideRows.Chain.leaf row283x2749l288678)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l289678)
 (WideRows.Chain.leaf row283x2749l290678))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x2749l291678)
 (WideRows.Chain.leaf row283x2749l292678)))))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2750 : Span 17 283 2750 2753 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)

end Conjectures.OddPerfect.ZelinskyZ12Tail283Part2699Part2753
