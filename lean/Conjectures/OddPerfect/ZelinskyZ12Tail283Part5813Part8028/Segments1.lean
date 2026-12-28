import Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.Arithmetic
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf52
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf53
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf54
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf55
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf56
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf57
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf58
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf59

namespace Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028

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
theorem piece7673 : Span 17 283 7673 7674 :=
  Span.wide (t:=553857024) (p:=184574015) (a:=7674) (b:=12310) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7673l7674)
 (WideRows.Chain.leaf row283x7673l8674))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7673l9674)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7673l10674)
 (WideRows.Chain.leaf row283x7673l11674))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7674 : Span 17 283 7674 7687 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7687 : Span 17 283 7687 7688 :=
  Span.wide (t:=554867712) (p:=184910785) (a:=7688) (b:=12298) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7687l7688)
 (WideRows.Chain.leaf row283x7687l8688))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7687l9688)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7687l10688)
 (WideRows.Chain.leaf row283x7687l11688))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7688 : Span 17 283 7688 7699 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7699 : Span 17 283 7699 7700 :=
  Span.wide (t:=555734016) (p:=185199445) (a:=7700) (b:=12288) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7699l7700)
 (WideRows.Chain.leaf row283x7699l8700))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7699l9700)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7699l10700)
 (WideRows.Chain.leaf row283x7699l11700))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7700 : Span 17 283 7700 7703 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7703 : Span 17 283 7703 7704 :=
  Span.wide (t:=556022784) (p:=185295665) (a:=7704) (b:=12285) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7703l7704)
 (WideRows.Chain.leaf row283x7703l8704))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7703l9704)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7703l10704)
 (WideRows.Chain.leaf row283x7703l11704))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7704 : Span 17 283 7704 7717 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7717 : Span 17 283 7717 7718 :=
  Span.wide (t:=557033472) (p:=185632435) (a:=7718) (b:=12273) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7717l7718)
 (WideRows.Chain.leaf row283x7717l8718))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7717l9718)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7717l10718)
 (WideRows.Chain.leaf row283x7717l11718))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7718 : Span 17 283 7718 7723 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7723 : Span 17 283 7723 7724 :=
  Span.wide (t:=557466624) (p:=185776765) (a:=7724) (b:=12268) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7723l7724)
 (WideRows.Chain.leaf row283x7723l8724))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7723l9724)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7723l10724)
 (WideRows.Chain.leaf row283x7723l11724))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7724 : Span 17 283 7724 7727 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7727 : Span 17 283 7727 7728 :=
  Span.wide (t:=557755392) (p:=185872985) (a:=7728) (b:=12265) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7727l7728)
 (WideRows.Chain.leaf row283x7727l8728))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7727l9728)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7727l10728)
 (WideRows.Chain.leaf row283x7727l11728))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7728 : Span 17 283 7728 7757 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7757 : Span 17 283 7757 7758 :=
  Span.wide (t:=559921152) (p:=186594635) (a:=7758) (b:=12239) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7757l7758)
 (WideRows.Chain.leaf row283x7757l8758))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7757l9758)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7757l10758)
 (WideRows.Chain.leaf row283x7757l11758))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7758 : Span 17 283 7758 7759 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7759 : Span 17 283 7759 7760 :=
  Span.wide (t:=560065536) (p:=186642745) (a:=7760) (b:=12238) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7759l7760)
 (WideRows.Chain.leaf row283x7759l8760))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7759l9760)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7759l10760)
 (WideRows.Chain.leaf row283x7759l11760))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7760 : Span 17 283 7760 7789 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7789 : Span 17 283 7789 7790 :=
  Span.wide (t:=562231296) (p:=187364395) (a:=7790) (b:=12213) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7789l7790)
 (WideRows.Chain.leaf row283x7789l8790))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7789l9790)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7789l10790)
 (WideRows.Chain.leaf row283x7789l11790))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7790 : Span 17 283 7790 7793 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7793 : Span 17 283 7793 7794 :=
  Span.wide (t:=562520064) (p:=187460615) (a:=7794) (b:=12210) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7793l7794)
 (WideRows.Chain.leaf row283x7793l8794))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7793l9794)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7793l10794)
 (WideRows.Chain.leaf row283x7793l11794))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7794 : Span 17 283 7794 7817 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7817 : Span 17 283 7817 7818 :=
  Span.wide (t:=564252672) (p:=188037935) (a:=7818) (b:=12190) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7817l7818)
 (WideRows.Chain.leaf row283x7817l8818))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7817l9818)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7817l10818)
 (WideRows.Chain.leaf row283x7817l11818))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7818 : Span 17 283 7818 7823 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7823 : Span 17 283 7823 7824 :=
  Span.wide (t:=564685824) (p:=188182265) (a:=7824) (b:=12185) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7823l7824)
 (WideRows.Chain.leaf row283x7823l8824))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7823l9824)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7823l10824)
 (WideRows.Chain.leaf row283x7823l11824))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7824 : Span 17 283 7824 7829 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7829 : Span 17 283 7829 7830 :=
  Span.wide (t:=565118976) (p:=188326595) (a:=7830) (b:=12181) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7829l7830)
 (WideRows.Chain.leaf row283x7829l8830))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7829l9830)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7829l10830)
 (WideRows.Chain.leaf row283x7829l11830))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7830 : Span 17 283 7830 7853 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7853 : Span 17 283 7853 7854 :=
  Span.wide (t:=566851584) (p:=188903915) (a:=7854) (b:=12161) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7853l7854)
 (WideRows.Chain.leaf row283x7853l8854))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7853l9854)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7853l10854)
 (WideRows.Chain.leaf row283x7853l11854))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7854 : Span 17 283 7854 7867 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7867 : Span 17 283 7867 7868 :=
  Span.wide (t:=567862272) (p:=189240685) (a:=7868) (b:=12150) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7867l7868)
 (WideRows.Chain.leaf row283x7867l8868))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7867l9868)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7867l10868)
 (WideRows.Chain.leaf row283x7867l11868))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7868 : Span 17 283 7868 7873 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7873 : Span 17 283 7873 7874 :=
  Span.wide (t:=568295424) (p:=189385015) (a:=7874) (b:=12145) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7873l7874)
 (WideRows.Chain.leaf row283x7873l8874))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7873l9874)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7873l10874)
 (WideRows.Chain.leaf row283x7873l11874))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7874 : Span 17 283 7874 7877 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7877 : Span 17 283 7877 7878 :=
  Span.wide (t:=568584192) (p:=189481235) (a:=7878) (b:=12142) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7877l7878)
 (WideRows.Chain.leaf row283x7877l8878))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7877l9878)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7877l10878)
 (WideRows.Chain.leaf row283x7877l11878))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7878 : Span 17 283 7878 7879 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7879 : Span 17 283 7879 7880 :=
  Span.wide (t:=568728576) (p:=189529345) (a:=7880) (b:=12141) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7879l7880)
 (WideRows.Chain.leaf row283x7879l8880))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7879l9880)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7879l10880)
 (WideRows.Chain.leaf row283x7879l11880))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7880 : Span 17 283 7880 7883 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7883 : Span 17 283 7883 7884 :=
  Span.wide (t:=569017344) (p:=189625565) (a:=7884) (b:=12137) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7883l7884)
 (WideRows.Chain.leaf row283x7883l8884))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7883l9884)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7883l10884)
 (WideRows.Chain.leaf row283x7883l11884))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7884 : Span 17 283 7884 7907 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7907 : Span 17 283 7907 7908 :=
  Span.wide (t:=570749952) (p:=190202885) (a:=7908) (b:=12119) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7907l7908)
 (WideRows.Chain.leaf row283x7907l8908))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7907l9908)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7907l10908)
 (WideRows.Chain.leaf row283x7907l11908))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7908 : Span 17 283 7908 7919 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7919 : Span 17 283 7919 7920 :=
  Span.wide (t:=571616256) (p:=190491545) (a:=7920) (b:=12109) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7919l7920)
 (WideRows.Chain.leaf row283x7919l8920))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7919l9920)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7919l10920)
 (WideRows.Chain.leaf row283x7919l11920))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7920 : Span 17 283 7920 7927 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7927 : Span 17 283 7927 7928 :=
  Span.wide (t:=572193792) (p:=190683985) (a:=7928) (b:=12103) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7927l7928)
 (WideRows.Chain.leaf row283x7927l8928))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7927l9928)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7927l10928)
 (WideRows.Chain.leaf row283x7927l11928))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7928 : Span 17 283 7928 7933 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7933 : Span 17 283 7933 7934 :=
  Span.wide (t:=572626944) (p:=190828315) (a:=7934) (b:=12098) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7933l7934)
 (WideRows.Chain.leaf row283x7933l8934))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7933l9934)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7933l10934)
 (WideRows.Chain.leaf row283x7933l11934))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7934 : Span 17 283 7934 7937 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7937 : Span 17 283 7937 7938 :=
  Span.wide (t:=572915712) (p:=190924535) (a:=7938) (b:=12095) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7937l7938)
 (WideRows.Chain.leaf row283x7937l8938))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7937l9938)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7937l10938)
 (WideRows.Chain.leaf row283x7937l11938))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7938 : Span 17 283 7938 7949 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7949 : Span 17 283 7949 7950 :=
  Span.wide (t:=573782016) (p:=191213195) (a:=7950) (b:=12086) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7949l7950)
 (WideRows.Chain.leaf row283x7949l8950))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7949l9950)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7949l10950)
 (WideRows.Chain.leaf row283x7949l11950))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7950 : Span 17 283 7950 7963 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7963 : Span 17 283 7963 7964 :=
  Span.wide (t:=574792704) (p:=191549965) (a:=7964) (b:=12075) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7963l7964)
 (WideRows.Chain.leaf row283x7963l8964))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7963l9964)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7963l10964)
 (WideRows.Chain.leaf row283x7963l11964))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7964 : Span 17 283 7964 7993 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7993 : Span 17 283 7993 7994 :=
  Span.wide (t:=576958464) (p:=192271615) (a:=7994) (b:=12052) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7993l7994)
 (WideRows.Chain.leaf row283x7993l8994))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7993l9994)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7993l10994)
 (WideRows.Chain.leaf row283x7993l11994))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7994 : Span 17 283 7994 8009 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece8009 : Span 17 283 8009 8010 :=
  Span.wide (t:=578113536) (p:=192656495) (a:=8010) (b:=12040) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x8009l8010)
 (WideRows.Chain.leaf row283x8009l9010))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x8009l10010)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x8009l11010)
 (WideRows.Chain.leaf row283x8009l12010))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece8010 : Span 17 283 8010 8017 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece8017 : Span 17 283 8017 8018 :=
  Span.wide (t:=578691072) (p:=192848935) (a:=8018) (b:=12034) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x8017l8018)
 (WideRows.Chain.leaf row283x8017l9018))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x8017l10018)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x8017l11018)
 (WideRows.Chain.leaf row283x8017l12018))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece8018 : Span 17 283 8018 8028 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)

end Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028
