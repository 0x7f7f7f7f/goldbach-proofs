import Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.Arithmetic
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2101Part2834.Leaf76
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2101Part2834.Leaf77
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2101Part2834.Leaf78
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2101Part2834.Leaf79
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2101Part2834.Leaf80
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2101Part2834.Leaf81
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2101Part2834.Leaf82
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2101Part2834.Leaf83
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2101Part2834.Leaf84
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2101Part2834.Leaf85
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2101Part2834.Leaf86
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2101Part2834.Leaf87
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2101Part2834.Leaf88
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2101Part2834.Leaf89

namespace Conjectures.OddPerfect.ZelinskyZ12Tail293Part2101Part2834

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
theorem piece2683 : Span 17 293 2683 2684 :=
  Span.wide (t:=200484864) (p:=66820115) (a:=8177) (b:=24531) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2683l8177)
 (WideRows.Chain.leaf row293x2683l9177))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2683l10177)
 (WideRows.Chain.leaf row293x2683l11177)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2683l12177)
 (WideRows.Chain.leaf row293x2683l13177))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2683l14177)
 (WideRows.Chain.leaf row293x2683l15177))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2683l16177)
 (WideRows.Chain.leaf row293x2683l17177))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2683l18177)
 (WideRows.Chain.leaf row293x2683l19177)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2683l20177)
 (WideRows.Chain.leaf row293x2683l21177))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2683l22177)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2683l23177)
 (WideRows.Chain.leaf row293x2683l24177))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2684 : Span 17 293 2684 2689 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2689 : Span 17 293 2689 2690 :=
  Span.wide (t:=200933376) (p:=66969545) (a:=8122) (b:=24365) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2689l8122)
 (WideRows.Chain.leaf row293x2689l9122))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2689l10122)
 (WideRows.Chain.leaf row293x2689l11122)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2689l12122)
 (WideRows.Chain.leaf row293x2689l13122))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2689l14122)
 (WideRows.Chain.leaf row293x2689l15122))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2689l16122)
 (WideRows.Chain.leaf row293x2689l17122))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2689l18122)
 (WideRows.Chain.leaf row293x2689l19122)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2689l20122)
 (WideRows.Chain.leaf row293x2689l21122))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2689l22122)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2689l23122)
 (WideRows.Chain.leaf row293x2689l24122))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2690 : Span 17 293 2690 2693 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2693 : Span 17 293 2693 2694 :=
  Span.wide (t:=201232384) (p:=67069165) (a:=8086) (b:=24256) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2693l8086)
 (WideRows.Chain.leaf row293x2693l9086))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2693l10086)
 (WideRows.Chain.leaf row293x2693l11086)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2693l12086)
 (WideRows.Chain.leaf row293x2693l13086))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2693l14086)
 (WideRows.Chain.leaf row293x2693l15086))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2693l16086)
 (WideRows.Chain.leaf row293x2693l17086))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2693l18086)
 (WideRows.Chain.leaf row293x2693l19086)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2693l20086)
 (WideRows.Chain.leaf row293x2693l21086))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2693l22086)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2693l23086)
 (WideRows.Chain.leaf row293x2693l24086))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2694 : Span 17 293 2694 2699 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2699 : Span 17 293 2699 2700 :=
  Span.wide (t:=201680896) (p:=67218595) (a:=8032) (b:=24095) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2699l8032)
 (WideRows.Chain.leaf row293x2699l9032))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2699l10032)
 (WideRows.Chain.leaf row293x2699l11032)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2699l12032)
 (WideRows.Chain.leaf row293x2699l13032))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2699l14032)
 (WideRows.Chain.leaf row293x2699l15032))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2699l16032)
 (WideRows.Chain.leaf row293x2699l17032))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2699l18032)
 (WideRows.Chain.leaf row293x2699l19032)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2699l20032)
 (WideRows.Chain.leaf row293x2699l21032))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2699l22032)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2699l23032)
 (WideRows.Chain.leaf row293x2699l24032))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2700 : Span 17 293 2700 2707 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2707 : Span 17 293 2707 2708 :=
  Span.wide (t:=202278912) (p:=67417835) (a:=7962) (b:=23885) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2707l7962)
 (WideRows.Chain.leaf row293x2707l8962))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2707l9962)
 (WideRows.Chain.leaf row293x2707l10962)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2707l11962)
 (WideRows.Chain.leaf row293x2707l12962))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2707l13962)
 (WideRows.Chain.leaf row293x2707l14962))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2707l15962)
 (WideRows.Chain.leaf row293x2707l16962))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2707l17962)
 (WideRows.Chain.leaf row293x2707l18962)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2707l19962)
 (WideRows.Chain.leaf row293x2707l20962))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2707l21962)
 (WideRows.Chain.leaf row293x2707l22962)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2708 : Span 17 293 2708 2713 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2713 : Span 17 293 2713 2714 :=
  Span.wide (t:=202727424) (p:=67567265) (a:=7911) (b:=23731) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2713l7911)
 (WideRows.Chain.leaf row293x2713l8911))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2713l9911)
 (WideRows.Chain.leaf row293x2713l10911)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2713l11911)
 (WideRows.Chain.leaf row293x2713l12911))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2713l13911)
 (WideRows.Chain.leaf row293x2713l14911))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2713l15911)
 (WideRows.Chain.leaf row293x2713l16911))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2713l17911)
 (WideRows.Chain.leaf row293x2713l18911)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2713l19911)
 (WideRows.Chain.leaf row293x2713l20911))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2713l21911)
 (WideRows.Chain.leaf row293x2713l22911)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2714 : Span 17 293 2714 2719 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2719 : Span 17 293 2719 2720 :=
  Span.wide (t:=203175936) (p:=67716695) (a:=7860) (b:=23579) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2719l7860)
 (WideRows.Chain.leaf row293x2719l8860))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2719l9860)
 (WideRows.Chain.leaf row293x2719l10860)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2719l11860)
 (WideRows.Chain.leaf row293x2719l12860))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2719l13860)
 (WideRows.Chain.leaf row293x2719l14860))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2719l15860)
 (WideRows.Chain.leaf row293x2719l16860))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2719l17860)
 (WideRows.Chain.leaf row293x2719l18860)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2719l19860)
 (WideRows.Chain.leaf row293x2719l20860))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2719l21860)
 (WideRows.Chain.leaf row293x2719l22860)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2720 : Span 17 293 2720 2729 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2729 : Span 17 293 2729 2730 :=
  Span.wide (t:=203923456) (p:=67965745) (a:=7778) (b:=23332) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2729l7778)
 (WideRows.Chain.leaf row293x2729l8778))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2729l9778)
 (WideRows.Chain.leaf row293x2729l10778)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2729l11778)
 (WideRows.Chain.leaf row293x2729l12778))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2729l13778)
 (WideRows.Chain.leaf row293x2729l14778))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2729l15778)
 (WideRows.Chain.leaf row293x2729l16778))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2729l17778)
 (WideRows.Chain.leaf row293x2729l18778)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2729l19778)
 (WideRows.Chain.leaf row293x2729l20778))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2729l21778)
 (WideRows.Chain.leaf row293x2729l22778)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2730 : Span 17 293 2730 2749 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2749 : Span 17 293 2749 2750 :=
  Span.wide (t:=205418496) (p:=68463845) (a:=7620) (b:=22858) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2749l7620)
 (WideRows.Chain.leaf row293x2749l8620))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2749l9620)
 (WideRows.Chain.leaf row293x2749l10620)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2749l11620)
 (WideRows.Chain.leaf row293x2749l12620))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2749l13620)
 (WideRows.Chain.leaf row293x2749l14620))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2749l15620)
 (WideRows.Chain.leaf row293x2749l16620))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2749l17620)
 (WideRows.Chain.leaf row293x2749l18620)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2749l19620)
 (WideRows.Chain.leaf row293x2749l20620))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2749l21620)
 (WideRows.Chain.leaf row293x2749l22620)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2750 : Span 17 293 2750 2753 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2753 : Span 17 293 2753 2754 :=
  Span.wide (t:=205717504) (p:=68563465) (a:=7589) (b:=22766) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2753l7589)
 (WideRows.Chain.leaf row293x2753l8589))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2753l9589)
 (WideRows.Chain.leaf row293x2753l10589)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2753l11589)
 (WideRows.Chain.leaf row293x2753l12589))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2753l13589)
 (WideRows.Chain.leaf row293x2753l14589))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2753l15589)
 (WideRows.Chain.leaf row293x2753l16589))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2753l17589)
 (WideRows.Chain.leaf row293x2753l18589)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2753l19589)
 (WideRows.Chain.leaf row293x2753l20589))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2753l21589)
 (WideRows.Chain.leaf row293x2753l22589)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2754 : Span 17 293 2754 2767 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2767 : Span 17 293 2767 2768 :=
  Span.wide (t:=206764032) (p:=68912135) (a:=7485) (b:=22453) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2767l7485)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2767l8485)
 (WideRows.Chain.leaf row293x2767l9485)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2767l10485)
 (WideRows.Chain.leaf row293x2767l11485))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2767l12485)
 (WideRows.Chain.leaf row293x2767l13485))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2767l14485)
 (WideRows.Chain.leaf row293x2767l15485))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2767l16485)
 (WideRows.Chain.leaf row293x2767l17485)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2767l18485)
 (WideRows.Chain.leaf row293x2767l19485))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2767l20485)
 (WideRows.Chain.leaf row293x2767l21485)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2768 : Span 17 293 2768 2777 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2777 : Span 17 293 2777 2778 :=
  Span.wide (t:=207511552) (p:=69161185) (a:=7412) (b:=22236) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2777l7412)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2777l8412)
 (WideRows.Chain.leaf row293x2777l9412)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2777l10412)
 (WideRows.Chain.leaf row293x2777l11412))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2777l12412)
 (WideRows.Chain.leaf row293x2777l13412))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2777l14412)
 (WideRows.Chain.leaf row293x2777l15412))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2777l16412)
 (WideRows.Chain.leaf row293x2777l17412)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2777l18412)
 (WideRows.Chain.leaf row293x2777l19412))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2777l20412)
 (WideRows.Chain.leaf row293x2777l21412)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2778 : Span 17 293 2778 2797 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2797 : Span 17 293 2797 2798 :=
  Span.wide (t:=209006592) (p:=69659285) (a:=7274) (b:=21820) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2797l7274)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2797l8274)
 (WideRows.Chain.leaf row293x2797l9274)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2797l10274)
 (WideRows.Chain.leaf row293x2797l11274))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2797l12274)
 (WideRows.Chain.leaf row293x2797l13274))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2797l14274)
 (WideRows.Chain.leaf row293x2797l15274))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2797l16274)
 (WideRows.Chain.leaf row293x2797l17274)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2797l18274)
 (WideRows.Chain.leaf row293x2797l19274))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2797l20274)
 (WideRows.Chain.leaf row293x2797l21274)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2798 : Span 17 293 2798 2803 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2803 : Span 17 293 2803 2804 :=
  Span.wide (t:=209455104) (p:=69808715) (a:=7233) (b:=21699) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2803l7233)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2803l8233)
 (WideRows.Chain.leaf row293x2803l9233)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2803l10233)
 (WideRows.Chain.leaf row293x2803l11233))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2803l12233)
 (WideRows.Chain.leaf row293x2803l13233))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2803l14233)
 (WideRows.Chain.leaf row293x2803l15233))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2803l16233)
 (WideRows.Chain.leaf row293x2803l17233)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2803l18233)
 (WideRows.Chain.leaf row293x2803l19233))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2803l20233)
 (WideRows.Chain.leaf row293x2803l21233)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2804 : Span 17 293 2804 2819 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2819 : Span 17 293 2819 2820 :=
  Span.wide (t:=210651136) (p:=70207195) (a:=7129) (b:=21386) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2819l7129)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2819l8129)
 (WideRows.Chain.leaf row293x2819l9129)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2819l10129)
 (WideRows.Chain.leaf row293x2819l11129))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2819l12129)
 (WideRows.Chain.leaf row293x2819l13129))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2819l14129)
 (WideRows.Chain.leaf row293x2819l15129))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2819l16129)
 (WideRows.Chain.leaf row293x2819l17129)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2819l18129)
 (WideRows.Chain.leaf row293x2819l19129))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2819l20129)
 (WideRows.Chain.leaf row293x2819l21129)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2820 : Span 17 293 2820 2833 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2833 : Span 17 293 2833 2834 :=
  Span.wide (t:=211697664) (p:=70555865) (a:=7041) (b:=21122) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2833l7041)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2833l8041)
 (WideRows.Chain.leaf row293x2833l9041)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2833l10041)
 (WideRows.Chain.leaf row293x2833l11041))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2833l12041)
 (WideRows.Chain.leaf row293x2833l13041))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2833l14041)
 (WideRows.Chain.leaf row293x2833l15041))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2833l16041)
 (WideRows.Chain.leaf row293x2833l17041)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x2833l18041)
 (WideRows.Chain.leaf row293x2833l19041))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x2833l20041)
 (WideRows.Chain.leaf row293x2833l21041)))))

end Conjectures.OddPerfect.ZelinskyZ12Tail293Part2101Part2834
