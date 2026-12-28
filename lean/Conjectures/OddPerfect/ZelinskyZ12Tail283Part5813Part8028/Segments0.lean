import Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.Arithmetic
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf0
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf1
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf10
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf11
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf12
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf13
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf14
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf15
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf16
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf17
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf18
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf19
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf2
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf20
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf21
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf22
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf23
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf24
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf25
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf26
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf27
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf28
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf29
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf3
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf30
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf31
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf32
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf33
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf34
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf35
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf36
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf37
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf38
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf39
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf4
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf40
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf41
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf42
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf43
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf44
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf45
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf46
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf47
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf48
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf49
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf5
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf50
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf51
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf52
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf6
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf7
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf8
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028.Leaf9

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
theorem piece5813 : Span 17 283 5813 5814 :=
  Span.wide (t:=419579904) (p:=139831715) (a:=5814) (b:=14851) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5813l5814)
 (WideRows.Chain.leaf row283x5813l6814))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5813l7814)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5813l8814)
 (WideRows.Chain.leaf row283x5813l9814))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5813l10814)
 (WideRows.Chain.leaf row283x5813l11814))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5813l12814)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5813l13814)
 (WideRows.Chain.leaf row283x5813l14814)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5814 : Span 17 283 5814 5827 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5827 : Span 17 283 5827 5828 :=
  Span.wide (t:=420590592) (p:=140168485) (a:=5828) (b:=14821) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5827l5828)
 (WideRows.Chain.leaf row283x5827l6828))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5827l7828)
 (WideRows.Chain.leaf row283x5827l8828)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5827l9828)
 (WideRows.Chain.leaf row283x5827l10828))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5827l11828)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5827l12828)
 (WideRows.Chain.leaf row283x5827l13828)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5828 : Span 17 283 5828 5839 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5839 : Span 17 283 5839 5840 :=
  Span.wide (t:=421456896) (p:=140457145) (a:=5840) (b:=14795) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5839l5840)
 (WideRows.Chain.leaf row283x5839l6840))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5839l7840)
 (WideRows.Chain.leaf row283x5839l8840)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5839l9840)
 (WideRows.Chain.leaf row283x5839l10840))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5839l11840)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5839l12840)
 (WideRows.Chain.leaf row283x5839l13840)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5840 : Span 17 283 5840 5843 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5843 : Span 17 283 5843 5844 :=
  Span.wide (t:=421745664) (p:=140553365) (a:=5844) (b:=14787) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5843l5844)
 (WideRows.Chain.leaf row283x5843l6844))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5843l7844)
 (WideRows.Chain.leaf row283x5843l8844)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5843l9844)
 (WideRows.Chain.leaf row283x5843l10844))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5843l11844)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5843l12844)
 (WideRows.Chain.leaf row283x5843l13844)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5844 : Span 17 283 5844 5857 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5857 : Span 17 283 5857 5858 :=
  Span.wide (t:=422756352) (p:=140890135) (a:=5858) (b:=14757) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5857l5858)
 (WideRows.Chain.leaf row283x5857l6858))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5857l7858)
 (WideRows.Chain.leaf row283x5857l8858)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5857l9858)
 (WideRows.Chain.leaf row283x5857l10858))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5857l11858)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5857l12858)
 (WideRows.Chain.leaf row283x5857l13858)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5858 : Span 17 283 5858 5867 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5867 : Span 17 283 5867 5868 :=
  Span.wide (t:=423478272) (p:=141130685) (a:=5868) (b:=14736) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5867l5868)
 (WideRows.Chain.leaf row283x5867l6868))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5867l7868)
 (WideRows.Chain.leaf row283x5867l8868)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5867l9868)
 (WideRows.Chain.leaf row283x5867l10868))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5867l11868)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5867l12868)
 (WideRows.Chain.leaf row283x5867l13868)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5868 : Span 17 283 5868 5869 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5869 : Span 17 283 5869 5870 :=
  Span.wide (t:=423622656) (p:=141178795) (a:=5870) (b:=14732) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5869l5870)
 (WideRows.Chain.leaf row283x5869l6870))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5869l7870)
 (WideRows.Chain.leaf row283x5869l8870)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5869l9870)
 (WideRows.Chain.leaf row283x5869l10870))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5869l11870)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5869l12870)
 (WideRows.Chain.leaf row283x5869l13870)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5870 : Span 17 283 5870 5879 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5879 : Span 17 283 5879 5880 :=
  Span.wide (t:=424344576) (p:=141419345) (a:=5880) (b:=14711) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5879l5880)
 (WideRows.Chain.leaf row283x5879l6880))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5879l7880)
 (WideRows.Chain.leaf row283x5879l8880)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5879l9880)
 (WideRows.Chain.leaf row283x5879l10880))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5879l11880)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5879l12880)
 (WideRows.Chain.leaf row283x5879l13880)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5880 : Span 17 283 5880 5897 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5897 : Span 17 283 5897 5898 :=
  Span.wide (t:=425644032) (p:=141852335) (a:=5898) (b:=14673) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5897l5898)
 (WideRows.Chain.leaf row283x5897l6898))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5897l7898)
 (WideRows.Chain.leaf row283x5897l8898)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5897l9898)
 (WideRows.Chain.leaf row283x5897l10898))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5897l11898)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5897l12898)
 (WideRows.Chain.leaf row283x5897l13898)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5898 : Span 17 283 5898 5903 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5903 : Span 17 283 5903 5904 :=
  Span.wide (t:=426077184) (p:=141996665) (a:=5904) (b:=14661) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5903l5904)
 (WideRows.Chain.leaf row283x5903l6904))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5903l7904)
 (WideRows.Chain.leaf row283x5903l8904)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5903l9904)
 (WideRows.Chain.leaf row283x5903l10904))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5903l11904)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5903l12904)
 (WideRows.Chain.leaf row283x5903l13904)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5904 : Span 17 283 5904 5923 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5923 : Span 17 283 5923 5924 :=
  Span.wide (t:=427521024) (p:=142477765) (a:=5924) (b:=14620) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5923l5924)
 (WideRows.Chain.leaf row283x5923l6924))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5923l7924)
 (WideRows.Chain.leaf row283x5923l8924)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5923l9924)
 (WideRows.Chain.leaf row283x5923l10924))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5923l11924)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5923l12924)
 (WideRows.Chain.leaf row283x5923l13924)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5924 : Span 17 283 5924 5927 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5927 : Span 17 283 5927 5928 :=
  Span.wide (t:=427809792) (p:=142573985) (a:=5928) (b:=14612) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5927l5928)
 (WideRows.Chain.leaf row283x5927l6928))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5927l7928)
 (WideRows.Chain.leaf row283x5927l8928)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5927l9928)
 (WideRows.Chain.leaf row283x5927l10928))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5927l11928)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5927l12928)
 (WideRows.Chain.leaf row283x5927l13928)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5928 : Span 17 283 5928 5939 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5939 : Span 17 283 5939 5940 :=
  Span.wide (t:=428676096) (p:=142862645) (a:=5940) (b:=14588) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5939l5940)
 (WideRows.Chain.leaf row283x5939l6940))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5939l7940)
 (WideRows.Chain.leaf row283x5939l8940)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5939l9940)
 (WideRows.Chain.leaf row283x5939l10940))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5939l11940)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5939l12940)
 (WideRows.Chain.leaf row283x5939l13940)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5940 : Span 17 283 5940 5953 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5953 : Span 17 283 5953 5954 :=
  Span.wide (t:=429686784) (p:=143199415) (a:=5954) (b:=14560) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5953l5954)
 (WideRows.Chain.leaf row283x5953l6954))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5953l7954)
 (WideRows.Chain.leaf row283x5953l8954)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5953l9954)
 (WideRows.Chain.leaf row283x5953l10954))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5953l11954)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5953l12954)
 (WideRows.Chain.leaf row283x5953l13954)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5954 : Span 17 283 5954 5987 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5987 : Span 17 283 5987 5988 :=
  Span.wide (t:=432141312) (p:=144017285) (a:=5988) (b:=14493) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5987l5988)
 (WideRows.Chain.leaf row283x5987l6988))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5987l7988)
 (WideRows.Chain.leaf row283x5987l8988)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5987l9988)
 (WideRows.Chain.leaf row283x5987l10988))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5987l11988)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5987l12988)
 (WideRows.Chain.leaf row283x5987l13988)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5988 : Span 17 283 5988 6007 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6007 : Span 17 283 6007 6008 :=
  Span.wide (t:=433585152) (p:=144498385) (a:=6008) (b:=14454) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6007l6008)
 (WideRows.Chain.leaf row283x6007l7008))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6007l8008)
 (WideRows.Chain.leaf row283x6007l9008)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6007l10008)
 (WideRows.Chain.leaf row283x6007l11008))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6007l12008)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6007l13008)
 (WideRows.Chain.leaf row283x6007l14008)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6008 : Span 17 283 6008 6029 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6029 : Span 17 283 6029 6030 :=
  Span.wide (t:=435173376) (p:=145027595) (a:=6030) (b:=14412) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6029l6030)
 (WideRows.Chain.leaf row283x6029l7030))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6029l8030)
 (WideRows.Chain.leaf row283x6029l9030)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6029l10030)
 (WideRows.Chain.leaf row283x6029l11030))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6029l12030)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6029l13030)
 (WideRows.Chain.leaf row283x6029l14030)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6030 : Span 17 283 6030 6037 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6037 : Span 17 283 6037 6038 :=
  Span.wide (t:=435750912) (p:=145220035) (a:=6038) (b:=14396) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6037l6038)
 (WideRows.Chain.leaf row283x6037l7038))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6037l8038)
 (WideRows.Chain.leaf row283x6037l9038)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6037l10038)
 (WideRows.Chain.leaf row283x6037l11038))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6037l12038)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6037l13038)
 (WideRows.Chain.leaf row283x6037l14038)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6038 : Span 17 283 6038 6043 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6043 : Span 17 283 6043 6044 :=
  Span.wide (t:=436184064) (p:=145364365) (a:=6044) (b:=14385) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6043l6044)
 (WideRows.Chain.leaf row283x6043l7044))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6043l8044)
 (WideRows.Chain.leaf row283x6043l9044)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6043l10044)
 (WideRows.Chain.leaf row283x6043l11044))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6043l12044)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6043l13044)
 (WideRows.Chain.leaf row283x6043l14044)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6044 : Span 17 283 6044 6047 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6047 : Span 17 283 6047 6048 :=
  Span.wide (t:=436472832) (p:=145460585) (a:=6048) (b:=14378) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6047l6048)
 (WideRows.Chain.leaf row283x6047l7048))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6047l8048)
 (WideRows.Chain.leaf row283x6047l9048)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6047l10048)
 (WideRows.Chain.leaf row283x6047l11048))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6047l12048)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6047l13048)
 (WideRows.Chain.leaf row283x6047l14048)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6048 : Span 17 283 6048 6067 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6067 : Span 17 283 6067 6068 :=
  Span.wide (t:=437916672) (p:=145941685) (a:=6068) (b:=14340) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6067l6068)
 (WideRows.Chain.leaf row283x6067l7068))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6067l8068)
 (WideRows.Chain.leaf row283x6067l9068)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6067l10068)
 (WideRows.Chain.leaf row283x6067l11068))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6067l12068)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6067l13068)
 (WideRows.Chain.leaf row283x6067l14068)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6068 : Span 17 283 6068 6073 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6073 : Span 17 283 6073 6074 :=
  Span.wide (t:=438349824) (p:=146086015) (a:=6074) (b:=14329) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6073l6074)
 (WideRows.Chain.leaf row283x6073l7074))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6073l8074)
 (WideRows.Chain.leaf row283x6073l9074)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6073l10074)
 (WideRows.Chain.leaf row283x6073l11074))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6073l12074)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6073l13074)
 (WideRows.Chain.leaf row283x6073l14074)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6074 : Span 17 283 6074 6079 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6079 : Span 17 283 6079 6080 :=
  Span.wide (t:=438782976) (p:=146230345) (a:=6080) (b:=14318) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6079l6080)
 (WideRows.Chain.leaf row283x6079l7080))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6079l8080)
 (WideRows.Chain.leaf row283x6079l9080)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6079l10080)
 (WideRows.Chain.leaf row283x6079l11080))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6079l12080)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6079l13080)
 (WideRows.Chain.leaf row283x6079l14080)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6080 : Span 17 283 6080 6089 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6089 : Span 17 283 6089 6090 :=
  Span.wide (t:=439504896) (p:=146470895) (a:=6090) (b:=14299) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6089l6090)
 (WideRows.Chain.leaf row283x6089l7090))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6089l8090)
 (WideRows.Chain.leaf row283x6089l9090)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6089l10090)
 (WideRows.Chain.leaf row283x6089l11090))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6089l12090)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6089l13090)
 (WideRows.Chain.leaf row283x6089l14090)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6090 : Span 17 283 6090 6113 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6113 : Span 17 283 6113 6114 :=
  Span.wide (t:=441237504) (p:=147048215) (a:=6114) (b:=14256) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6113l6114)
 (WideRows.Chain.leaf row283x6113l7114))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6113l8114)
 (WideRows.Chain.leaf row283x6113l9114)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6113l10114)
 (WideRows.Chain.leaf row283x6113l11114))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6113l12114)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6113l13114)
 (WideRows.Chain.leaf row283x6113l14114)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6114 : Span 17 283 6114 6133 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6133 : Span 17 283 6133 6134 :=
  Span.wide (t:=442681344) (p:=147529315) (a:=6134) (b:=14220) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6133l6134)
 (WideRows.Chain.leaf row283x6133l7134))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6133l8134)
 (WideRows.Chain.leaf row283x6133l9134)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6133l10134)
 (WideRows.Chain.leaf row283x6133l11134))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6133l12134)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6133l13134)
 (WideRows.Chain.leaf row283x6133l14134)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6134 : Span 17 283 6134 6143 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6143 : Span 17 283 6143 6144 :=
  Span.wide (t:=443403264) (p:=147769865) (a:=6144) (b:=14202) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6143l6144)
 (WideRows.Chain.leaf row283x6143l7144))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6143l8144)
 (WideRows.Chain.leaf row283x6143l9144)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6143l10144)
 (WideRows.Chain.leaf row283x6143l11144))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6143l12144)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6143l13144)
 (WideRows.Chain.leaf row283x6143l14144)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6144 : Span 17 283 6144 6163 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6163 : Span 17 283 6163 6164 :=
  Span.wide (t:=444847104) (p:=148250965) (a:=6164) (b:=14166) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6163l6164)
 (WideRows.Chain.leaf row283x6163l7164))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6163l8164)
 (WideRows.Chain.leaf row283x6163l9164)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6163l10164)
 (WideRows.Chain.leaf row283x6163l11164))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6163l12164)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6163l13164)
 (WideRows.Chain.leaf row283x6163l14164)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6164 : Span 17 283 6164 6173 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6173 : Span 17 283 6173 6174 :=
  Span.wide (t:=445569024) (p:=148491515) (a:=6174) (b:=14149) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6173l6174)
 (WideRows.Chain.leaf row283x6173l7174))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6173l8174)
 (WideRows.Chain.leaf row283x6173l9174)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6173l10174)
 (WideRows.Chain.leaf row283x6173l11174))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6173l12174)
 (WideRows.Chain.leaf row283x6173l13174))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6174 : Span 17 283 6174 6197 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6197 : Span 17 283 6197 6198 :=
  Span.wide (t:=447301632) (p:=149068835) (a:=6198) (b:=14107) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6197l6198)
 (WideRows.Chain.leaf row283x6197l7198))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6197l8198)
 (WideRows.Chain.leaf row283x6197l9198)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6197l10198)
 (WideRows.Chain.leaf row283x6197l11198))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6197l12198)
 (WideRows.Chain.leaf row283x6197l13198))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6198 : Span 17 283 6198 6199 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6199 : Span 17 283 6199 6200 :=
  Span.wide (t:=447446016) (p:=149116945) (a:=6200) (b:=14104) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6199l6200)
 (WideRows.Chain.leaf row283x6199l7200))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6199l8200)
 (WideRows.Chain.leaf row283x6199l9200)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6199l10200)
 (WideRows.Chain.leaf row283x6199l11200))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6199l12200)
 (WideRows.Chain.leaf row283x6199l13200))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6200 : Span 17 283 6200 6203 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6203 : Span 17 283 6203 6204 :=
  Span.wide (t:=447734784) (p:=149213165) (a:=6204) (b:=14097) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6203l6204)
 (WideRows.Chain.leaf row283x6203l7204))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6203l8204)
 (WideRows.Chain.leaf row283x6203l9204)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6203l10204)
 (WideRows.Chain.leaf row283x6203l11204))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6203l12204)
 (WideRows.Chain.leaf row283x6203l13204))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6204 : Span 17 283 6204 6217 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6217 : Span 17 283 6217 6218 :=
  Span.wide (t:=448745472) (p:=149549935) (a:=6218) (b:=14073) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6217l6218)
 (WideRows.Chain.leaf row283x6217l7218))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6217l8218)
 (WideRows.Chain.leaf row283x6217l9218)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6217l10218)
 (WideRows.Chain.leaf row283x6217l11218))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6217l12218)
 (WideRows.Chain.leaf row283x6217l13218))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6218 : Span 17 283 6218 6229 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6229 : Span 17 283 6229 6230 :=
  Span.wide (t:=449611776) (p:=149838595) (a:=6230) (b:=14052) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6229l6230)
 (WideRows.Chain.leaf row283x6229l7230))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6229l8230)
 (WideRows.Chain.leaf row283x6229l9230)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6229l10230)
 (WideRows.Chain.leaf row283x6229l11230))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6229l12230)
 (WideRows.Chain.leaf row283x6229l13230))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6230 : Span 17 283 6230 6247 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6247 : Span 17 283 6247 6248 :=
  Span.wide (t:=450911232) (p:=150271585) (a:=6248) (b:=14022) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6247l6248)
 (WideRows.Chain.leaf row283x6247l7248))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6247l8248)
 (WideRows.Chain.leaf row283x6247l9248)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6247l10248)
 (WideRows.Chain.leaf row283x6247l11248))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6247l12248)
 (WideRows.Chain.leaf row283x6247l13248))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6248 : Span 17 283 6248 6263 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6263 : Span 17 283 6263 6264 :=
  Span.wide (t:=452066304) (p:=150656465) (a:=6264) (b:=13995) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6263l6264)
 (WideRows.Chain.leaf row283x6263l7264))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6263l8264)
 (WideRows.Chain.leaf row283x6263l9264)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6263l10264)
 (WideRows.Chain.leaf row283x6263l11264))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6263l12264)
 (WideRows.Chain.leaf row283x6263l13264))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6264 : Span 17 283 6264 6269 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6269 : Span 17 283 6269 6270 :=
  Span.wide (t:=452499456) (p:=150800795) (a:=6270) (b:=13985) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6269l6270)
 (WideRows.Chain.leaf row283x6269l7270))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6269l8270)
 (WideRows.Chain.leaf row283x6269l9270)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6269l10270)
 (WideRows.Chain.leaf row283x6269l11270))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6269l12270)
 (WideRows.Chain.leaf row283x6269l13270))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6270 : Span 17 283 6270 6277 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6277 : Span 17 283 6277 6278 :=
  Span.wide (t:=453076992) (p:=150993235) (a:=6278) (b:=13972) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6277l6278)
 (WideRows.Chain.leaf row283x6277l7278))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6277l8278)
 (WideRows.Chain.leaf row283x6277l9278)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6277l10278)
 (WideRows.Chain.leaf row283x6277l11278))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6277l12278)
 (WideRows.Chain.leaf row283x6277l13278))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6278 : Span 17 283 6278 6287 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6287 : Span 17 283 6287 6288 :=
  Span.wide (t:=453798912) (p:=151233785) (a:=6288) (b:=13955) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6287l6288)
 (WideRows.Chain.leaf row283x6287l7288))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6287l8288)
 (WideRows.Chain.leaf row283x6287l9288)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6287l10288)
 (WideRows.Chain.leaf row283x6287l11288))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6287l12288)
 (WideRows.Chain.leaf row283x6287l13288))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6288 : Span 17 283 6288 6299 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6299 : Span 17 283 6299 6300 :=
  Span.wide (t:=454665216) (p:=151522445) (a:=6300) (b:=13936) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6299l6300)
 (WideRows.Chain.leaf row283x6299l7300))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6299l8300)
 (WideRows.Chain.leaf row283x6299l9300)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6299l10300)
 (WideRows.Chain.leaf row283x6299l11300))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6299l12300)
 (WideRows.Chain.leaf row283x6299l13300))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6300 : Span 17 283 6300 6317 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6317 : Span 17 283 6317 6318 :=
  Span.wide (t:=455964672) (p:=151955435) (a:=6318) (b:=13907) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6317l6318)
 (WideRows.Chain.leaf row283x6317l7318))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6317l8318)
 (WideRows.Chain.leaf row283x6317l9318)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6317l10318)
 (WideRows.Chain.leaf row283x6317l11318))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6317l12318)
 (WideRows.Chain.leaf row283x6317l13318))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6318 : Span 17 283 6318 6323 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6323 : Span 17 283 6323 6324 :=
  Span.wide (t:=456397824) (p:=152099765) (a:=6324) (b:=13897) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6323l6324)
 (WideRows.Chain.leaf row283x6323l7324))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6323l8324)
 (WideRows.Chain.leaf row283x6323l9324)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6323l10324)
 (WideRows.Chain.leaf row283x6323l11324))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6323l12324)
 (WideRows.Chain.leaf row283x6323l13324))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6324 : Span 17 283 6324 6329 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6329 : Span 17 283 6329 6330 :=
  Span.wide (t:=456830976) (p:=152244095) (a:=6330) (b:=13887) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6329l6330)
 (WideRows.Chain.leaf row283x6329l7330))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6329l8330)
 (WideRows.Chain.leaf row283x6329l9330)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6329l10330)
 (WideRows.Chain.leaf row283x6329l11330))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6329l12330)
 (WideRows.Chain.leaf row283x6329l13330))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6330 : Span 17 283 6330 6337 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6337 : Span 17 283 6337 6338 :=
  Span.wide (t:=457408512) (p:=152436535) (a:=6338) (b:=13874) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6337l6338)
 (WideRows.Chain.leaf row283x6337l7338))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6337l8338)
 (WideRows.Chain.leaf row283x6337l9338)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6337l10338)
 (WideRows.Chain.leaf row283x6337l11338))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6337l12338)
 (WideRows.Chain.leaf row283x6337l13338))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6338 : Span 17 283 6338 6343 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6343 : Span 17 283 6343 6344 :=
  Span.wide (t:=457841664) (p:=152580865) (a:=6344) (b:=13865) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6343l6344)
 (WideRows.Chain.leaf row283x6343l7344))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6343l8344)
 (WideRows.Chain.leaf row283x6343l9344)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6343l10344)
 (WideRows.Chain.leaf row283x6343l11344))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6343l12344)
 (WideRows.Chain.leaf row283x6343l13344))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6344 : Span 17 283 6344 6353 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6353 : Span 17 283 6353 6354 :=
  Span.wide (t:=458563584) (p:=152821415) (a:=6354) (b:=13849) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6353l6354)
 (WideRows.Chain.leaf row283x6353l7354))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6353l8354)
 (WideRows.Chain.leaf row283x6353l9354)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6353l10354)
 (WideRows.Chain.leaf row283x6353l11354))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6353l12354)
 (WideRows.Chain.leaf row283x6353l13354))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6354 : Span 17 283 6354 6367 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6367 : Span 17 283 6367 6368 :=
  Span.wide (t:=459574272) (p:=153158185) (a:=6368) (b:=13827) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6367l6368)
 (WideRows.Chain.leaf row283x6367l7368))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6367l8368)
 (WideRows.Chain.leaf row283x6367l9368)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6367l10368)
 (WideRows.Chain.leaf row283x6367l11368))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6367l12368)
 (WideRows.Chain.leaf row283x6367l13368))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6368 : Span 17 283 6368 6373 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6373 : Span 17 283 6373 6374 :=
  Span.wide (t:=460007424) (p:=153302515) (a:=6374) (b:=13817) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6373l6374)
 (WideRows.Chain.leaf row283x6373l7374))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6373l8374)
 (WideRows.Chain.leaf row283x6373l9374)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6373l10374)
 (WideRows.Chain.leaf row283x6373l11374))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6373l12374)
 (WideRows.Chain.leaf row283x6373l13374))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6374 : Span 17 283 6374 6379 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6379 : Span 17 283 6379 6380 :=
  Span.wide (t:=460440576) (p:=153446845) (a:=6380) (b:=13808) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6379l6380)
 (WideRows.Chain.leaf row283x6379l7380))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6379l8380)
 (WideRows.Chain.leaf row283x6379l9380)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6379l10380)
 (WideRows.Chain.leaf row283x6379l11380))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6379l12380)
 (WideRows.Chain.leaf row283x6379l13380))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6380 : Span 17 283 6380 6389 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6389 : Span 17 283 6389 6390 :=
  Span.wide (t:=461162496) (p:=153687395) (a:=6390) (b:=13792) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6389l6390)
 (WideRows.Chain.leaf row283x6389l7390))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6389l8390)
 (WideRows.Chain.leaf row283x6389l9390)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6389l10390)
 (WideRows.Chain.leaf row283x6389l11390))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6389l12390)
 (WideRows.Chain.leaf row283x6389l13390))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6390 : Span 17 283 6390 6397 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6397 : Span 17 283 6397 6398 :=
  Span.wide (t:=461740032) (p:=153879835) (a:=6398) (b:=13780) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6397l6398)
 (WideRows.Chain.leaf row283x6397l7398))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6397l8398)
 (WideRows.Chain.leaf row283x6397l9398)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6397l10398)
 (WideRows.Chain.leaf row283x6397l11398))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6397l12398)
 (WideRows.Chain.leaf row283x6397l13398))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6398 : Span 17 283 6398 6449 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6449 : Span 17 283 6449 6450 :=
  Span.wide (t:=465494016) (p:=155130695) (a:=6450) (b:=13701) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6449l6450)
 (WideRows.Chain.leaf row283x6449l7450))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6449l8450)
 (WideRows.Chain.leaf row283x6449l9450)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6449l10450)
 (WideRows.Chain.leaf row283x6449l11450))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6449l12450)
 (WideRows.Chain.leaf row283x6449l13450))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6450 : Span 17 283 6450 6469 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6469 : Span 17 283 6469 6470 :=
  Span.wide (t:=466937856) (p:=155611795) (a:=6470) (b:=13671) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6469l6470)
 (WideRows.Chain.leaf row283x6469l7470))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6469l8470)
 (WideRows.Chain.leaf row283x6469l9470)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6469l10470)
 (WideRows.Chain.leaf row283x6469l11470))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6469l12470)
 (WideRows.Chain.leaf row283x6469l13470))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6470 : Span 17 283 6470 6473 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6473 : Span 17 283 6473 6474 :=
  Span.wide (t:=467226624) (p:=155708015) (a:=6474) (b:=13665) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6473l6474)
 (WideRows.Chain.leaf row283x6473l7474))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6473l8474)
 (WideRows.Chain.leaf row283x6473l9474)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6473l10474)
 (WideRows.Chain.leaf row283x6473l11474))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6473l12474)
 (WideRows.Chain.leaf row283x6473l13474))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6474 : Span 17 283 6474 6547 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6547 : Span 17 283 6547 6548 :=
  Span.wide (t:=472568832) (p:=157488085) (a:=6548) (b:=13557) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6547l6548)
 (WideRows.Chain.leaf row283x6547l7548))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6547l8548)
 (WideRows.Chain.leaf row283x6547l9548)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6547l10548)
 (WideRows.Chain.leaf row283x6547l11548))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6547l12548)
 (WideRows.Chain.leaf row283x6547l13548))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6548 : Span 17 283 6548 6553 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6553 : Span 17 283 6553 6554 :=
  Span.wide (t:=473001984) (p:=157632415) (a:=6554) (b:=13549) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6553l6554)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6553l7554)
 (WideRows.Chain.leaf row283x6553l8554)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6553l9554)
 (WideRows.Chain.leaf row283x6553l10554))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6553l11554)
 (WideRows.Chain.leaf row283x6553l12554))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6554 : Span 17 283 6554 6569 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6569 : Span 17 283 6569 6570 :=
  Span.wide (t:=474157056) (p:=158017295) (a:=6570) (b:=13526) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6569l6570)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6569l7570)
 (WideRows.Chain.leaf row283x6569l8570)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6569l9570)
 (WideRows.Chain.leaf row283x6569l10570))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6569l11570)
 (WideRows.Chain.leaf row283x6569l12570))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6570 : Span 17 283 6570 6577 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6577 : Span 17 283 6577 6578 :=
  Span.wide (t:=474734592) (p:=158209735) (a:=6578) (b:=13515) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6577l6578)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6577l7578)
 (WideRows.Chain.leaf row283x6577l8578)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6577l9578)
 (WideRows.Chain.leaf row283x6577l10578))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6577l11578)
 (WideRows.Chain.leaf row283x6577l12578))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6578 : Span 17 283 6578 6599 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6599 : Span 17 283 6599 6600 :=
  Span.wide (t:=476322816) (p:=158738945) (a:=6600) (b:=13484) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6599l6600)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6599l7600)
 (WideRows.Chain.leaf row283x6599l8600)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6599l9600)
 (WideRows.Chain.leaf row283x6599l10600))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6599l11600)
 (WideRows.Chain.leaf row283x6599l12600))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6600 : Span 17 283 6600 6607 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6607 : Span 17 283 6607 6608 :=
  Span.wide (t:=476900352) (p:=158931385) (a:=6608) (b:=13473) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6607l6608)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6607l7608)
 (WideRows.Chain.leaf row283x6607l8608)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6607l9608)
 (WideRows.Chain.leaf row283x6607l10608))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6607l11608)
 (WideRows.Chain.leaf row283x6607l12608))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6608 : Span 17 283 6608 6619 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6619 : Span 17 283 6619 6620 :=
  Span.wide (t:=477766656) (p:=159220045) (a:=6620) (b:=13456) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6619l6620)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6619l7620)
 (WideRows.Chain.leaf row283x6619l8620)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6619l9620)
 (WideRows.Chain.leaf row283x6619l10620))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6619l11620)
 (WideRows.Chain.leaf row283x6619l12620))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6620 : Span 17 283 6620 6637 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6637 : Span 17 283 6637 6638 :=
  Span.wide (t:=479066112) (p:=159653035) (a:=6638) (b:=13431) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6637l6638)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6637l7638)
 (WideRows.Chain.leaf row283x6637l8638)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6637l9638)
 (WideRows.Chain.leaf row283x6637l10638))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6637l11638)
 (WideRows.Chain.leaf row283x6637l12638))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6638 : Span 17 283 6638 6653 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6653 : Span 17 283 6653 6654 :=
  Span.wide (t:=480221184) (p:=160037915) (a:=6654) (b:=13410) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6653l6654)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6653l7654)
 (WideRows.Chain.leaf row283x6653l8654)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6653l9654)
 (WideRows.Chain.leaf row283x6653l10654))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6653l11654)
 (WideRows.Chain.leaf row283x6653l12654))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6654 : Span 17 283 6654 6659 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6659 : Span 17 283 6659 6660 :=
  Span.wide (t:=480654336) (p:=160182245) (a:=6660) (b:=13402) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6659l6660)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6659l7660)
 (WideRows.Chain.leaf row283x6659l8660)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6659l9660)
 (WideRows.Chain.leaf row283x6659l10660))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6659l11660)
 (WideRows.Chain.leaf row283x6659l12660))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6660 : Span 17 283 6660 6673 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6673 : Span 17 283 6673 6674 :=
  Span.wide (t:=481665024) (p:=160519015) (a:=6674) (b:=13383) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6673l6674)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6673l7674)
 (WideRows.Chain.leaf row283x6673l8674)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6673l9674)
 (WideRows.Chain.leaf row283x6673l10674))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6673l11674)
 (WideRows.Chain.leaf row283x6673l12674))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6674 : Span 17 283 6674 6679 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6679 : Span 17 283 6679 6680 :=
  Span.wide (t:=482098176) (p:=160663345) (a:=6680) (b:=13375) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6679l6680)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6679l7680)
 (WideRows.Chain.leaf row283x6679l8680)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6679l9680)
 (WideRows.Chain.leaf row283x6679l10680))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6679l11680)
 (WideRows.Chain.leaf row283x6679l12680))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6680 : Span 17 283 6680 6689 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6689 : Span 17 283 6689 6690 :=
  Span.wide (t:=482820096) (p:=160903895) (a:=6690) (b:=13361) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6689l6690)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6689l7690)
 (WideRows.Chain.leaf row283x6689l8690)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6689l9690)
 (WideRows.Chain.leaf row283x6689l10690))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6689l11690)
 (WideRows.Chain.leaf row283x6689l12690))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6690 : Span 17 283 6690 6703 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6703 : Span 17 283 6703 6704 :=
  Span.wide (t:=483830784) (p:=161240665) (a:=6704) (b:=13343) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6703l6704)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6703l7704)
 (WideRows.Chain.leaf row283x6703l8704)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6703l9704)
 (WideRows.Chain.leaf row283x6703l10704))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6703l11704)
 (WideRows.Chain.leaf row283x6703l12704))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6704 : Span 17 283 6704 6709 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6709 : Span 17 283 6709 6710 :=
  Span.wide (t:=484263936) (p:=161384995) (a:=6710) (b:=13335) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6709l6710)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6709l7710)
 (WideRows.Chain.leaf row283x6709l8710)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6709l9710)
 (WideRows.Chain.leaf row283x6709l10710))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6709l11710)
 (WideRows.Chain.leaf row283x6709l12710))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6710 : Span 17 283 6710 6719 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6719 : Span 17 283 6719 6720 :=
  Span.wide (t:=484985856) (p:=161625545) (a:=6720) (b:=13322) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6719l6720)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6719l7720)
 (WideRows.Chain.leaf row283x6719l8720)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6719l9720)
 (WideRows.Chain.leaf row283x6719l10720))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6719l11720)
 (WideRows.Chain.leaf row283x6719l12720))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6720 : Span 17 283 6720 6737 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6737 : Span 17 283 6737 6738 :=
  Span.wide (t:=486285312) (p:=162058535) (a:=6738) (b:=13298) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6737l6738)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6737l7738)
 (WideRows.Chain.leaf row283x6737l8738)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6737l9738)
 (WideRows.Chain.leaf row283x6737l10738))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6737l11738)
 (WideRows.Chain.leaf row283x6737l12738))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6738 : Span 17 283 6738 6763 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6763 : Span 17 283 6763 6764 :=
  Span.wide (t:=488162304) (p:=162683965) (a:=6764) (b:=13265) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6763l6764)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6763l7764)
 (WideRows.Chain.leaf row283x6763l8764)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6763l9764)
 (WideRows.Chain.leaf row283x6763l10764))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6763l11764)
 (WideRows.Chain.leaf row283x6763l12764))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6764 : Span 17 283 6764 6779 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6779 : Span 17 283 6779 6780 :=
  Span.wide (t:=489317376) (p:=163068845) (a:=6780) (b:=13244) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6779l6780)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6779l7780)
 (WideRows.Chain.leaf row283x6779l8780)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6779l9780)
 (WideRows.Chain.leaf row283x6779l10780))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6779l11780)
 (WideRows.Chain.leaf row283x6779l12780))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6780 : Span 17 283 6780 6803 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6803 : Span 17 283 6803 6804 :=
  Span.wide (t:=491049984) (p:=163646165) (a:=6804) (b:=13214) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6803l6804)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6803l7804)
 (WideRows.Chain.leaf row283x6803l8804)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6803l9804)
 (WideRows.Chain.leaf row283x6803l10804))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6803l11804)
 (WideRows.Chain.leaf row283x6803l12804))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6804 : Span 17 283 6804 6823 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6823 : Span 17 283 6823 6824 :=
  Span.wide (t:=492493824) (p:=164127265) (a:=6824) (b:=13189) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6823l6824)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6823l7824)
 (WideRows.Chain.leaf row283x6823l8824)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6823l9824)
 (WideRows.Chain.leaf row283x6823l10824))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6823l11824)
 (WideRows.Chain.leaf row283x6823l12824))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6824 : Span 17 283 6824 6827 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6827 : Span 17 283 6827 6828 :=
  Span.wide (t:=492782592) (p:=164223485) (a:=6828) (b:=13184) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6827l6828)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6827l7828)
 (WideRows.Chain.leaf row283x6827l8828)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6827l9828)
 (WideRows.Chain.leaf row283x6827l10828))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6827l11828)
 (WideRows.Chain.leaf row283x6827l12828))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6828 : Span 17 283 6828 6829 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6829 : Span 17 283 6829 6830 :=
  Span.wide (t:=492926976) (p:=164271595) (a:=6830) (b:=13181) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6829l6830)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6829l7830)
 (WideRows.Chain.leaf row283x6829l8830)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6829l9830)
 (WideRows.Chain.leaf row283x6829l10830))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6829l11830)
 (WideRows.Chain.leaf row283x6829l12830))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6830 : Span 17 283 6830 6833 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6833 : Span 17 283 6833 6834 :=
  Span.wide (t:=493215744) (p:=164367815) (a:=6834) (b:=13176) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6833l6834)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6833l7834)
 (WideRows.Chain.leaf row283x6833l8834)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6833l9834)
 (WideRows.Chain.leaf row283x6833l10834))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6833l11834)
 (WideRows.Chain.leaf row283x6833l12834))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6834 : Span 17 283 6834 6857 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6857 : Span 17 283 6857 6858 :=
  Span.wide (t:=494948352) (p:=164945135) (a:=6858) (b:=13147) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6857l6858)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6857l7858)
 (WideRows.Chain.leaf row283x6857l8858)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6857l9858)
 (WideRows.Chain.leaf row283x6857l10858))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6857l11858)
 (WideRows.Chain.leaf row283x6857l12858))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6858 : Span 17 283 6858 6863 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6863 : Span 17 283 6863 6864 :=
  Span.wide (t:=495381504) (p:=165089465) (a:=6864) (b:=13140) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6863l6864)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6863l7864)
 (WideRows.Chain.leaf row283x6863l8864)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6863l9864)
 (WideRows.Chain.leaf row283x6863l10864))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6863l11864)
 (WideRows.Chain.leaf row283x6863l12864))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6864 : Span 17 283 6864 6883 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6883 : Span 17 283 6883 6884 :=
  Span.wide (t:=496825344) (p:=165570565) (a:=6884) (b:=13115) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6883l6884)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6883l7884)
 (WideRows.Chain.leaf row283x6883l8884)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6883l9884)
 (WideRows.Chain.leaf row283x6883l10884))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6883l11884)
 (WideRows.Chain.leaf row283x6883l12884))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6884 : Span 17 283 6884 6899 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6899 : Span 17 283 6899 6900 :=
  Span.wide (t:=497980416) (p:=165955445) (a:=6900) (b:=13096) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6899l6900)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6899l7900)
 (WideRows.Chain.leaf row283x6899l8900)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6899l9900)
 (WideRows.Chain.leaf row283x6899l10900))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6899l11900)
 (WideRows.Chain.leaf row283x6899l12900))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6900 : Span 17 283 6900 6907 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6907 : Span 17 283 6907 6908 :=
  Span.wide (t:=498557952) (p:=166147885) (a:=6908) (b:=13086) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6907l6908)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6907l7908)
 (WideRows.Chain.leaf row283x6907l8908)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6907l9908)
 (WideRows.Chain.leaf row283x6907l10908))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6907l11908)
 (WideRows.Chain.leaf row283x6907l12908))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6908 : Span 17 283 6908 6917 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6917 : Span 17 283 6917 6918 :=
  Span.wide (t:=499279872) (p:=166388435) (a:=6918) (b:=13074) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6917l6918)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6917l7918)
 (WideRows.Chain.leaf row283x6917l8918)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6917l9918)
 (WideRows.Chain.leaf row283x6917l10918))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6917l11918)
 (WideRows.Chain.leaf row283x6917l12918))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6918 : Span 17 283 6918 6947 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6947 : Span 17 283 6947 6948 :=
  Span.wide (t:=501445632) (p:=167110085) (a:=6948) (b:=13039) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6947l6948)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6947l7948)
 (WideRows.Chain.leaf row283x6947l8948)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6947l9948)
 (WideRows.Chain.leaf row283x6947l10948))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6947l11948)
 (WideRows.Chain.leaf row283x6947l12948))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6948 : Span 17 283 6948 6949 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6949 : Span 17 283 6949 6950 :=
  Span.wide (t:=501590016) (p:=167158195) (a:=6950) (b:=13037) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6949l6950)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6949l7950)
 (WideRows.Chain.leaf row283x6949l8950)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6949l9950)
 (WideRows.Chain.leaf row283x6949l10950))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6949l11950)
 (WideRows.Chain.leaf row283x6949l12950))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6950 : Span 17 283 6950 6959 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6959 : Span 17 283 6959 6960 :=
  Span.wide (t:=502311936) (p:=167398745) (a:=6960) (b:=13025) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6959l6960)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6959l7960)
 (WideRows.Chain.leaf row283x6959l8960)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6959l9960)
 (WideRows.Chain.leaf row283x6959l10960))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6959l11960)
 (WideRows.Chain.leaf row283x6959l12960))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6960 : Span 17 283 6960 6967 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6967 : Span 17 283 6967 6968 :=
  Span.wide (t:=502889472) (p:=167591185) (a:=6968) (b:=13016) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6967l6968)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6967l7968)
 (WideRows.Chain.leaf row283x6967l8968)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6967l9968)
 (WideRows.Chain.leaf row283x6967l10968))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6967l11968)
 (WideRows.Chain.leaf row283x6967l12968))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6968 : Span 17 283 6968 6977 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6977 : Span 17 283 6977 6978 :=
  Span.wide (t:=503611392) (p:=167831735) (a:=6978) (b:=13004) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6977l6978)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6977l7978)
 (WideRows.Chain.leaf row283x6977l8978)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6977l9978)
 (WideRows.Chain.leaf row283x6977l10978))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6977l11978)
 (WideRows.Chain.leaf row283x6977l12978))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6978 : Span 17 283 6978 6983 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6983 : Span 17 283 6983 6984 :=
  Span.wide (t:=504044544) (p:=167976065) (a:=6984) (b:=12997) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6983l6984)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6983l7984)
 (WideRows.Chain.leaf row283x6983l8984)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6983l9984)
 (WideRows.Chain.leaf row283x6983l10984))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6983l11984)
 (WideRows.Chain.leaf row283x6983l12984))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6984 : Span 17 283 6984 6997 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6997 : Span 17 283 6997 6998 :=
  Span.wide (t:=505055232) (p:=168312835) (a:=6998) (b:=12981) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x6997l6998)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6997l7998)
 (WideRows.Chain.leaf row283x6997l8998)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6997l9998)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x6997l10998)
 (WideRows.Chain.leaf row283x6997l11998))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6998 : Span 17 283 6998 7013 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7013 : Span 17 283 7013 7014 :=
  Span.wide (t:=506210304) (p:=168697715) (a:=7014) (b:=12963) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7013l7014)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7013l8014)
 (WideRows.Chain.leaf row283x7013l9014)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7013l10014)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7013l11014)
 (WideRows.Chain.leaf row283x7013l12014))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7014 : Span 17 283 7014 7019 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7019 : Span 17 283 7019 7020 :=
  Span.wide (t:=506643456) (p:=168842045) (a:=7020) (b:=12956) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7019l7020)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7019l8020)
 (WideRows.Chain.leaf row283x7019l9020)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7019l10020)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7019l11020)
 (WideRows.Chain.leaf row283x7019l12020))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7020 : Span 17 283 7020 7027 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7027 : Span 17 283 7027 7028 :=
  Span.wide (t:=507220992) (p:=169034485) (a:=7028) (b:=12947) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7027l7028)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7027l8028)
 (WideRows.Chain.leaf row283x7027l9028)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7027l10028)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7027l11028)
 (WideRows.Chain.leaf row283x7027l12028))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7028 : Span 17 283 7028 7043 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7043 : Span 17 283 7043 7044 :=
  Span.wide (t:=508376064) (p:=169419365) (a:=7044) (b:=12929) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7043l7044)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7043l8044)
 (WideRows.Chain.leaf row283x7043l9044)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7043l10044)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7043l11044)
 (WideRows.Chain.leaf row283x7043l12044))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7044 : Span 17 283 7044 7057 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7057 : Span 17 283 7057 7058 :=
  Span.wide (t:=509386752) (p:=169756135) (a:=7058) (b:=12913) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7057l7058)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7057l8058)
 (WideRows.Chain.leaf row283x7057l9058)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7057l10058)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7057l11058)
 (WideRows.Chain.leaf row283x7057l12058))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7058 : Span 17 283 7058 7069 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7069 : Span 17 283 7069 7070 :=
  Span.wide (t:=510253056) (p:=170044795) (a:=7070) (b:=12900) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7069l7070)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7069l8070)
 (WideRows.Chain.leaf row283x7069l9070)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7069l10070)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7069l11070)
 (WideRows.Chain.leaf row283x7069l12070))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7070 : Span 17 283 7070 7079 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7079 : Span 17 283 7079 7080 :=
  Span.wide (t:=510974976) (p:=170285345) (a:=7080) (b:=12889) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7079l7080)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7079l8080)
 (WideRows.Chain.leaf row283x7079l9080)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7079l10080)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7079l11080)
 (WideRows.Chain.leaf row283x7079l12080))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7080 : Span 17 283 7080 7103 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7103 : Span 17 283 7103 7104 :=
  Span.wide (t:=512707584) (p:=170862665) (a:=7104) (b:=12862) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7103l7104)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7103l8104)
 (WideRows.Chain.leaf row283x7103l9104)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7103l10104)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7103l11104)
 (WideRows.Chain.leaf row283x7103l12104))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7104 : Span 17 283 7104 7109 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7109 : Span 17 283 7109 7110 :=
  Span.wide (t:=513140736) (p:=171006995) (a:=7110) (b:=12856) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7109l7110)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7109l8110)
 (WideRows.Chain.leaf row283x7109l9110)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7109l10110)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7109l11110)
 (WideRows.Chain.leaf row283x7109l12110))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7110 : Span 17 283 7110 7127 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7127 : Span 17 283 7127 7128 :=
  Span.wide (t:=514440192) (p:=171439985) (a:=7128) (b:=12836) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7127l7128)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7127l8128)
 (WideRows.Chain.leaf row283x7127l9128)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7127l10128)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7127l11128)
 (WideRows.Chain.leaf row283x7127l12128))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7128 : Span 17 283 7128 7129 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7129 : Span 17 283 7129 7130 :=
  Span.wide (t:=514584576) (p:=171488095) (a:=7130) (b:=12834) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7129l7130)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7129l8130)
 (WideRows.Chain.leaf row283x7129l9130)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7129l10130)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7129l11130)
 (WideRows.Chain.leaf row283x7129l12130))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7130 : Span 17 283 7130 7159 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7159 : Span 17 283 7159 7160 :=
  Span.wide (t:=516750336) (p:=172209745) (a:=7160) (b:=12802) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7159l7160)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7159l8160)
 (WideRows.Chain.leaf row283x7159l9160)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7159l10160)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7159l11160)
 (WideRows.Chain.leaf row283x7159l12160))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7160 : Span 17 283 7160 7177 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7177 : Span 17 283 7177 7178 :=
  Span.wide (t:=518049792) (p:=172642735) (a:=7178) (b:=12783) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7177l7178)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7177l8178)
 (WideRows.Chain.leaf row283x7177l9178)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7177l10178)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7177l11178)
 (WideRows.Chain.leaf row283x7177l12178))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7178 : Span 17 283 7178 7187 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7187 : Span 17 283 7187 7188 :=
  Span.wide (t:=518771712) (p:=172883285) (a:=7188) (b:=12772) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7187l7188)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7187l8188)
 (WideRows.Chain.leaf row283x7187l9188)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7187l10188)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7187l11188)
 (WideRows.Chain.leaf row283x7187l12188))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7188 : Span 17 283 7188 7193 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7193 : Span 17 283 7193 7194 :=
  Span.wide (t:=519204864) (p:=173027615) (a:=7194) (b:=12766) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7193l7194)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7193l8194)
 (WideRows.Chain.leaf row283x7193l9194)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7193l10194)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7193l11194)
 (WideRows.Chain.leaf row283x7193l12194))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7194 : Span 17 283 7194 7207 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7207 : Span 17 283 7207 7208 :=
  Span.wide (t:=520215552) (p:=173364385) (a:=7208) (b:=12751) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7207l7208)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7207l8208)
 (WideRows.Chain.leaf row283x7207l9208)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7207l10208)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7207l11208)
 (WideRows.Chain.leaf row283x7207l12208))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7208 : Span 17 283 7208 7213 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7213 : Span 17 283 7213 7214 :=
  Span.wide (t:=520648704) (p:=173508715) (a:=7214) (b:=12745) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7213l7214)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7213l8214)
 (WideRows.Chain.leaf row283x7213l9214)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7213l10214)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7213l11214)
 (WideRows.Chain.leaf row283x7213l12214))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7214 : Span 17 283 7214 7219 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7219 : Span 17 283 7219 7220 :=
  Span.wide (t:=521081856) (p:=173653045) (a:=7220) (b:=12739) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7219l7220)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7219l8220)
 (WideRows.Chain.leaf row283x7219l9220)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7219l10220)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7219l11220)
 (WideRows.Chain.leaf row283x7219l12220))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7220 : Span 17 283 7220 7229 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7229 : Span 17 283 7229 7230 :=
  Span.wide (t:=521803776) (p:=173893595) (a:=7230) (b:=12728) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7229l7230)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7229l8230)
 (WideRows.Chain.leaf row283x7229l9230)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7229l10230)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7229l11230)
 (WideRows.Chain.leaf row283x7229l12230))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7230 : Span 17 283 7230 7237 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7237 : Span 17 283 7237 7238 :=
  Span.wide (t:=522381312) (p:=174086035) (a:=7238) (b:=12720) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7237l7238)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7237l8238)
 (WideRows.Chain.leaf row283x7237l9238)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7237l10238)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7237l11238)
 (WideRows.Chain.leaf row283x7237l12238))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7238 : Span 17 283 7238 7247 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7247 : Span 17 283 7247 7248 :=
  Span.wide (t:=523103232) (p:=174326585) (a:=7248) (b:=12710) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7247l7248)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7247l8248)
 (WideRows.Chain.leaf row283x7247l9248)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7247l10248)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7247l11248)
 (WideRows.Chain.leaf row283x7247l12248))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7248 : Span 17 283 7248 7253 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7253 : Span 17 283 7253 7254 :=
  Span.wide (t:=523536384) (p:=174470915) (a:=7254) (b:=12704) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7253l7254)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7253l8254)
 (WideRows.Chain.leaf row283x7253l9254)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7253l10254)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7253l11254)
 (WideRows.Chain.leaf row283x7253l12254))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7254 : Span 17 283 7254 7283 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7283 : Span 17 283 7283 7284 :=
  Span.wide (t:=525702144) (p:=175192565) (a:=7284) (b:=12673) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7283l7284)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7283l8284)
 (WideRows.Chain.leaf row283x7283l9284)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7283l10284)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7283l11284)
 (WideRows.Chain.leaf row283x7283l12284))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7284 : Span 17 283 7284 7297 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7297 : Span 17 283 7297 7298 :=
  Span.wide (t:=526712832) (p:=175529335) (a:=7298) (b:=12659) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7297l7298)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7297l8298)
 (WideRows.Chain.leaf row283x7297l9298)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7297l10298)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7297l11298)
 (WideRows.Chain.leaf row283x7297l12298))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7298 : Span 17 283 7298 7307 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7307 : Span 17 283 7307 7308 :=
  Span.wide (t:=527434752) (p:=175769885) (a:=7308) (b:=12649) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7307l7308)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7307l8308)
 (WideRows.Chain.leaf row283x7307l9308)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7307l10308)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7307l11308)
 (WideRows.Chain.leaf row283x7307l12308))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7308 : Span 17 283 7308 7309 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7309 : Span 17 283 7309 7310 :=
  Span.wide (t:=527579136) (p:=175817995) (a:=7310) (b:=12647) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7309l7310)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7309l8310)
 (WideRows.Chain.leaf row283x7309l9310)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7309l10310)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7309l11310)
 (WideRows.Chain.leaf row283x7309l12310))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7310 : Span 17 283 7310 7333 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7333 : Span 17 283 7333 7334 :=
  Span.wide (t:=529311744) (p:=176395315) (a:=7334) (b:=12623) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7333l7334)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7333l8334)
 (WideRows.Chain.leaf row283x7333l9334)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7333l10334)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7333l11334)
 (WideRows.Chain.leaf row283x7333l12334))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7334 : Span 17 283 7334 7349 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7349 : Span 17 283 7349 7350 :=
  Span.wide (t:=530466816) (p:=176780195) (a:=7350) (b:=12608) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7349l7350)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7349l8350)
 (WideRows.Chain.leaf row283x7349l9350)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7349l10350)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7349l11350)
 (WideRows.Chain.leaf row283x7349l12350))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7350 : Span 17 283 7350 7369 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7369 : Span 17 283 7369 7370 :=
  Span.wide (t:=531910656) (p:=177261295) (a:=7370) (b:=12588) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7369l7370)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7369l8370)
 (WideRows.Chain.leaf row283x7369l9370)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7369l10370)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7369l11370)
 (WideRows.Chain.leaf row283x7369l12370))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7370 : Span 17 283 7370 7393 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7393 : Span 17 283 7393 7394 :=
  Span.wide (t:=533643264) (p:=177838615) (a:=7394) (b:=12565) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7393l7394)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7393l8394)
 (WideRows.Chain.leaf row283x7393l9394)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7393l10394)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7393l11394)
 (WideRows.Chain.leaf row283x7393l12394))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7394 : Span 17 283 7394 7417 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7417 : Span 17 283 7417 7418 :=
  Span.wide (t:=535375872) (p:=178415935) (a:=7418) (b:=12542) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7417l7418)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7417l8418)
 (WideRows.Chain.leaf row283x7417l9418)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7417l10418)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7417l11418)
 (WideRows.Chain.leaf row283x7417l12418))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7418 : Span 17 283 7418 7433 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7433 : Span 17 283 7433 7434 :=
  Span.wide (t:=536530944) (p:=178800815) (a:=7434) (b:=12527) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7433l7434)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7433l8434)
 (WideRows.Chain.leaf row283x7433l9434)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7433l10434)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7433l11434)
 (WideRows.Chain.leaf row283x7433l12434))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7434 : Span 17 283 7434 7457 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7457 : Span 17 283 7457 7458 :=
  Span.wide (t:=538263552) (p:=179378135) (a:=7458) (b:=12504) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7457l7458)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7457l8458)
 (WideRows.Chain.leaf row283x7457l9458)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7457l10458)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7457l11458)
 (WideRows.Chain.leaf row283x7457l12458))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7458 : Span 17 283 7458 7459 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7459 : Span 17 283 7459 7460 :=
  Span.wide (t:=538407936) (p:=179426245) (a:=7460) (b:=12502) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7459l7460)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7459l8460)
 (WideRows.Chain.leaf row283x7459l9460)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7459l10460)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7459l11460)
 (WideRows.Chain.leaf row283x7459l12460))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7460 : Span 17 283 7460 7477 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7477 : Span 17 283 7477 7478 :=
  Span.wide (t:=539707392) (p:=179859235) (a:=7478) (b:=12485) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7477l7478)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7477l8478)
 (WideRows.Chain.leaf row283x7477l9478)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7477l10478)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7477l11478)
 (WideRows.Chain.leaf row283x7477l12478))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7478 : Span 17 283 7478 7487 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7487 : Span 17 283 7487 7488 :=
  Span.wide (t:=540429312) (p:=180099785) (a:=7488) (b:=12476) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7487l7488)
 (WideRows.Chain.leaf row283x7487l8488))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7487l9488)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7487l10488)
 (WideRows.Chain.leaf row283x7487l11488))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7488 : Span 17 283 7488 7489 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7489 : Span 17 283 7489 7490 :=
  Span.wide (t:=540573696) (p:=180147895) (a:=7490) (b:=12474) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7489l7490)
 (WideRows.Chain.leaf row283x7489l8490))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7489l9490)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7489l10490)
 (WideRows.Chain.leaf row283x7489l11490))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7490 : Span 17 283 7490 7499 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7499 : Span 17 283 7499 7500 :=
  Span.wide (t:=541295616) (p:=180388445) (a:=7500) (b:=12465) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7499l7500)
 (WideRows.Chain.leaf row283x7499l8500))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7499l9500)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7499l10500)
 (WideRows.Chain.leaf row283x7499l11500))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7500 : Span 17 283 7500 7507 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7507 : Span 17 283 7507 7508 :=
  Span.wide (t:=541873152) (p:=180580885) (a:=7508) (b:=12458) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7507l7508)
 (WideRows.Chain.leaf row283x7507l8508))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7507l9508)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7507l10508)
 (WideRows.Chain.leaf row283x7507l11508))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7508 : Span 17 283 7508 7517 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7517 : Span 17 283 7517 7518 :=
  Span.wide (t:=542595072) (p:=180821435) (a:=7518) (b:=12448) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7517l7518)
 (WideRows.Chain.leaf row283x7517l8518))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7517l9518)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7517l10518)
 (WideRows.Chain.leaf row283x7517l11518))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7518 : Span 17 283 7518 7523 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7523 : Span 17 283 7523 7524 :=
  Span.wide (t:=543028224) (p:=180965765) (a:=7524) (b:=12443) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7523l7524)
 (WideRows.Chain.leaf row283x7523l8524))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7523l9524)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7523l10524)
 (WideRows.Chain.leaf row283x7523l11524))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7524 : Span 17 283 7524 7529 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7529 : Span 17 283 7529 7530 :=
  Span.wide (t:=543461376) (p:=181110095) (a:=7530) (b:=12438) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7529l7530)
 (WideRows.Chain.leaf row283x7529l8530))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7529l9530)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7529l10530)
 (WideRows.Chain.leaf row283x7529l11530))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7530 : Span 17 283 7530 7537 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7537 : Span 17 283 7537 7538 :=
  Span.wide (t:=544038912) (p:=181302535) (a:=7538) (b:=12430) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7537l7538)
 (WideRows.Chain.leaf row283x7537l8538))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7537l9538)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7537l10538)
 (WideRows.Chain.leaf row283x7537l11538))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7538 : Span 17 283 7538 7547 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7547 : Span 17 283 7547 7548 :=
  Span.wide (t:=544760832) (p:=181543085) (a:=7548) (b:=12421) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7547l7548)
 (WideRows.Chain.leaf row283x7547l8548))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7547l9548)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7547l10548)
 (WideRows.Chain.leaf row283x7547l11548))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7548 : Span 17 283 7548 7559 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7559 : Span 17 283 7559 7560 :=
  Span.wide (t:=545627136) (p:=181831745) (a:=7560) (b:=12410) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7559l7560)
 (WideRows.Chain.leaf row283x7559l8560))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7559l9560)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7559l10560)
 (WideRows.Chain.leaf row283x7559l11560))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7560 : Span 17 283 7560 7573 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7573 : Span 17 283 7573 7574 :=
  Span.wide (t:=546637824) (p:=182168515) (a:=7574) (b:=12398) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7573l7574)
 (WideRows.Chain.leaf row283x7573l8574))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7573l9574)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7573l10574)
 (WideRows.Chain.leaf row283x7573l11574))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7574 : Span 17 283 7574 7577 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7577 : Span 17 283 7577 7578 :=
  Span.wide (t:=546926592) (p:=182264735) (a:=7578) (b:=12394) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7577l7578)
 (WideRows.Chain.leaf row283x7577l8578))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7577l9578)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7577l10578)
 (WideRows.Chain.leaf row283x7577l11578))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7578 : Span 17 283 7578 7589 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7589 : Span 17 283 7589 7590 :=
  Span.wide (t:=547792896) (p:=182553395) (a:=7590) (b:=12384) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7589l7590)
 (WideRows.Chain.leaf row283x7589l8590))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7589l9590)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7589l10590)
 (WideRows.Chain.leaf row283x7589l11590))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7590 : Span 17 283 7590 7603 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7603 : Span 17 283 7603 7604 :=
  Span.wide (t:=548803584) (p:=182890165) (a:=7604) (b:=12371) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7603l7604)
 (WideRows.Chain.leaf row283x7603l8604))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7603l9604)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7603l10604)
 (WideRows.Chain.leaf row283x7603l11604))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7604 : Span 17 283 7604 7607 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7607 : Span 17 283 7607 7608 :=
  Span.wide (t:=549092352) (p:=182986385) (a:=7608) (b:=12368) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7607l7608)
 (WideRows.Chain.leaf row283x7607l8608))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7607l9608)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7607l10608)
 (WideRows.Chain.leaf row283x7607l11608))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7608 : Span 17 283 7608 7639 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7639 : Span 17 283 7639 7640 :=
  Span.wide (t:=551402496) (p:=183756145) (a:=7640) (b:=12340) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7639l7640)
 (WideRows.Chain.leaf row283x7639l8640))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7639l9640)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7639l10640)
 (WideRows.Chain.leaf row283x7639l11640))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7640 : Span 17 283 7640 7643 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7643 : Span 17 283 7643 7644 :=
  Span.wide (t:=551691264) (p:=183852365) (a:=7644) (b:=12336) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7643l7644)
 (WideRows.Chain.leaf row283x7643l8644))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7643l9644)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7643l10644)
 (WideRows.Chain.leaf row283x7643l11644))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7644 : Span 17 283 7644 7649 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7649 : Span 17 283 7649 7650 :=
  Span.wide (t:=552124416) (p:=183996695) (a:=7650) (b:=12331) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7649l7650)
 (WideRows.Chain.leaf row283x7649l8650))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7649l9650)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7649l10650)
 (WideRows.Chain.leaf row283x7649l11650))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7650 : Span 17 283 7650 7669 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7669 : Span 17 283 7669 7670 :=
  Span.wide (t:=553568256) (p:=184477795) (a:=7670) (b:=12314) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x7669l7670)
 (WideRows.Chain.leaf row283x7669l8670))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7669l9670)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x7669l10670)
 (WideRows.Chain.leaf row283x7669l11670))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece7670 : Span 17 283 7670 7673 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)

end Conjectures.OddPerfect.ZelinskyZ12Tail283Part5813Part8028
