import Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.Arithmetic
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3049Part3989.Leaf75
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3049Part3989.Leaf76
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3049Part3989.Leaf77
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3049Part3989.Leaf78
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3049Part3989.Leaf79
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3049Part3989.Leaf80
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3049Part3989.Leaf81
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3049Part3989.Leaf82
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3049Part3989.Leaf83
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3049Part3989.Leaf84
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3049Part3989.Leaf85
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3049Part3989.Leaf86
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3049Part3989.Leaf87
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3049Part3989.Leaf88
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3049Part3989.Leaf89
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3049Part3989.Leaf90
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3049Part3989.Leaf91
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3049Part3989.Leaf92
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3049Part3989.Leaf93
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3049Part3989.Leaf94
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3049Part3989.Leaf95
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3049Part3989.Leaf96
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3049Part3989.Leaf97

namespace Conjectures.OddPerfect.ZelinskyZ12Tail283Part3049Part3989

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
theorem piece3719 : Span 17 283 3719 3720 :=
  Span.wide (t:=268409856) (p:=89460545) (a:=9511) (b:=28533) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3719l9511)
 (WideRows.Chain.leaf row283x3719l10511))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3719l11511)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3719l12511)
 (WideRows.Chain.leaf row283x3719l13511))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3719l14511)
 (WideRows.Chain.leaf row283x3719l15511))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3719l16511)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3719l17511)
 (WideRows.Chain.leaf row283x3719l18511)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3719l19511)
 (WideRows.Chain.leaf row283x3719l20511))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3719l21511)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3719l22511)
 (WideRows.Chain.leaf row283x3719l23511))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3719l24511)
 (WideRows.Chain.leaf row283x3719l25511))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3719l26511)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3719l27511)
 (WideRows.Chain.leaf row283x3719l28511))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3720 : Span 17 283 3720 3727 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3727 : Span 17 283 3727 3728 :=
  Span.wide (t:=268987392) (p:=89652985) (a:=9460) (b:=28378) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3727l9460)
 (WideRows.Chain.leaf row283x3727l10460))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3727l11460)
 (WideRows.Chain.leaf row283x3727l12460)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3727l13460)
 (WideRows.Chain.leaf row283x3727l14460))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3727l15460)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3727l16460)
 (WideRows.Chain.leaf row283x3727l17460)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3727l18460)
 (WideRows.Chain.leaf row283x3727l19460))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3727l20460)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3727l21460)
 (WideRows.Chain.leaf row283x3727l22460))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3727l23460)
 (WideRows.Chain.leaf row283x3727l24460))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3727l25460)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3727l26460)
 (WideRows.Chain.leaf row283x3727l27460))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3728 : Span 17 283 3728 3733 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3733 : Span 17 283 3733 3734 :=
  Span.wide (t:=269420544) (p:=89797315) (a:=9421) (b:=28262) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3733l9421)
 (WideRows.Chain.leaf row283x3733l10421))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3733l11421)
 (WideRows.Chain.leaf row283x3733l12421)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3733l13421)
 (WideRows.Chain.leaf row283x3733l14421))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3733l15421)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3733l16421)
 (WideRows.Chain.leaf row283x3733l17421)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3733l18421)
 (WideRows.Chain.leaf row283x3733l19421))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3733l20421)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3733l21421)
 (WideRows.Chain.leaf row283x3733l22421))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3733l23421)
 (WideRows.Chain.leaf row283x3733l24421))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3733l25421)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3733l26421)
 (WideRows.Chain.leaf row283x3733l27421))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3734 : Span 17 283 3734 3739 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3739 : Span 17 283 3739 3740 :=
  Span.wide (t:=269853696) (p:=89941645) (a:=9383) (b:=28148) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3739l9383)
 (WideRows.Chain.leaf row283x3739l10383))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3739l11383)
 (WideRows.Chain.leaf row283x3739l12383)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3739l13383)
 (WideRows.Chain.leaf row283x3739l14383))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3739l15383)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3739l16383)
 (WideRows.Chain.leaf row283x3739l17383)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3739l18383)
 (WideRows.Chain.leaf row283x3739l19383))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3739l20383)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3739l21383)
 (WideRows.Chain.leaf row283x3739l22383))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3739l23383)
 (WideRows.Chain.leaf row283x3739l24383))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3739l25383)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3739l26383)
 (WideRows.Chain.leaf row283x3739l27383))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3740 : Span 17 283 3740 3767 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3767 : Span 17 283 3767 3768 :=
  Span.wide (t:=271875072) (p:=90615185) (a:=9211) (b:=27633) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3767l9211)
 (WideRows.Chain.leaf row283x3767l10211))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3767l11211)
 (WideRows.Chain.leaf row283x3767l12211)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3767l13211)
 (WideRows.Chain.leaf row283x3767l14211))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3767l15211)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3767l16211)
 (WideRows.Chain.leaf row283x3767l17211)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3767l18211)
 (WideRows.Chain.leaf row283x3767l19211))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3767l20211)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3767l21211)
 (WideRows.Chain.leaf row283x3767l22211))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3767l23211)
 (WideRows.Chain.leaf row283x3767l24211))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3767l25211)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3767l26211)
 (WideRows.Chain.leaf row283x3767l27211))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3768 : Span 17 283 3768 3769 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3769 : Span 17 283 3769 3770 :=
  Span.wide (t:=272019456) (p:=90663295) (a:=9199) (b:=27597) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3769l9199)
 (WideRows.Chain.leaf row283x3769l10199))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3769l11199)
 (WideRows.Chain.leaf row283x3769l12199)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3769l13199)
 (WideRows.Chain.leaf row283x3769l14199))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3769l15199)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3769l16199)
 (WideRows.Chain.leaf row283x3769l17199)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3769l18199)
 (WideRows.Chain.leaf row283x3769l19199))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3769l20199)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3769l21199)
 (WideRows.Chain.leaf row283x3769l22199))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3769l23199)
 (WideRows.Chain.leaf row283x3769l24199))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3769l25199)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3769l26199)
 (WideRows.Chain.leaf row283x3769l27199))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3770 : Span 17 283 3770 3779 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3779 : Span 17 283 3779 3780 :=
  Span.wide (t:=272741376) (p:=90903845) (a:=9140) (b:=27420) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3779l9140)
 (WideRows.Chain.leaf row283x3779l10140))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3779l11140)
 (WideRows.Chain.leaf row283x3779l12140)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3779l13140)
 (WideRows.Chain.leaf row283x3779l14140))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3779l15140)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3779l16140)
 (WideRows.Chain.leaf row283x3779l17140)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3779l18140)
 (WideRows.Chain.leaf row283x3779l19140))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3779l20140)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3779l21140)
 (WideRows.Chain.leaf row283x3779l22140))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3779l23140)
 (WideRows.Chain.leaf row283x3779l24140))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3779l25140)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3779l26140)
 (WideRows.Chain.leaf row283x3779l27140))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3780 : Span 17 283 3780 3793 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3793 : Span 17 283 3793 3794 :=
  Span.wide (t:=273752064) (p:=91240615) (a:=9059) (b:=27177) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3793l9059)
 (WideRows.Chain.leaf row283x3793l10059))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3793l11059)
 (WideRows.Chain.leaf row283x3793l12059)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3793l13059)
 (WideRows.Chain.leaf row283x3793l14059))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3793l15059)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3793l16059)
 (WideRows.Chain.leaf row283x3793l17059)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3793l18059)
 (WideRows.Chain.leaf row283x3793l19059))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3793l20059)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3793l21059)
 (WideRows.Chain.leaf row283x3793l22059))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3793l23059)
 (WideRows.Chain.leaf row283x3793l24059))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3793l25059)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3793l26059)
 (WideRows.Chain.leaf row283x3793l27059))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3794 : Span 17 283 3794 3797 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3797 : Span 17 283 3797 3798 :=
  Span.wide (t:=274040832) (p:=91336835) (a:=9037) (b:=27109) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3797l9037)
 (WideRows.Chain.leaf row283x3797l10037))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3797l11037)
 (WideRows.Chain.leaf row283x3797l12037)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3797l13037)
 (WideRows.Chain.leaf row283x3797l14037))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3797l15037)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3797l16037)
 (WideRows.Chain.leaf row283x3797l17037)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3797l18037)
 (WideRows.Chain.leaf row283x3797l19037))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3797l20037)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3797l21037)
 (WideRows.Chain.leaf row283x3797l22037))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3797l23037)
 (WideRows.Chain.leaf row283x3797l24037))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3797l25037)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3797l26037)
 (WideRows.Chain.leaf row283x3797l27037))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3798 : Span 17 283 3798 3803 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3803 : Span 17 283 3803 3804 :=
  Span.wide (t:=274473984) (p:=91481165) (a:=9003) (b:=27008) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3803l9003)
 (WideRows.Chain.leaf row283x3803l10003))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3803l11003)
 (WideRows.Chain.leaf row283x3803l12003)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3803l13003)
 (WideRows.Chain.leaf row283x3803l14003))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3803l15003)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3803l16003)
 (WideRows.Chain.leaf row283x3803l17003)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3803l18003)
 (WideRows.Chain.leaf row283x3803l19003))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3803l20003)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3803l21003)
 (WideRows.Chain.leaf row283x3803l22003))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3803l23003)
 (WideRows.Chain.leaf row283x3803l24003))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3803l25003)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3803l26003)
 (WideRows.Chain.leaf row283x3803l27003))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3804 : Span 17 283 3804 3823 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3823 : Span 17 283 3823 3824 :=
  Span.wide (t:=275917824) (p:=91962265) (a:=8893) (b:=26677) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3823l8893)
 (WideRows.Chain.leaf row283x3823l9893))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3823l10893)
 (WideRows.Chain.leaf row283x3823l11893)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3823l12893)
 (WideRows.Chain.leaf row283x3823l13893))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3823l14893)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3823l15893)
 (WideRows.Chain.leaf row283x3823l16893)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3823l17893)
 (WideRows.Chain.leaf row283x3823l18893))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3823l19893)
 (WideRows.Chain.leaf row283x3823l20893)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3823l21893)
 (WideRows.Chain.leaf row283x3823l22893))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3823l23893)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3823l24893)
 (WideRows.Chain.leaf row283x3823l25893))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3824 : Span 17 283 3824 3833 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3833 : Span 17 283 3833 3834 :=
  Span.wide (t:=276639744) (p:=92202815) (a:=8839) (b:=26516) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3833l8839)
 (WideRows.Chain.leaf row283x3833l9839))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3833l10839)
 (WideRows.Chain.leaf row283x3833l11839)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3833l12839)
 (WideRows.Chain.leaf row283x3833l13839))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3833l14839)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3833l15839)
 (WideRows.Chain.leaf row283x3833l16839)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3833l17839)
 (WideRows.Chain.leaf row283x3833l18839))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3833l19839)
 (WideRows.Chain.leaf row283x3833l20839)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3833l21839)
 (WideRows.Chain.leaf row283x3833l22839))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3833l23839)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3833l24839)
 (WideRows.Chain.leaf row283x3833l25839))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3834 : Span 17 283 3834 3847 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3847 : Span 17 283 3847 3848 :=
  Span.wide (t:=277650432) (p:=92539585) (a:=8766) (b:=26296) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3847l8766)
 (WideRows.Chain.leaf row283x3847l9766))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3847l10766)
 (WideRows.Chain.leaf row283x3847l11766)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3847l12766)
 (WideRows.Chain.leaf row283x3847l13766))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3847l14766)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3847l15766)
 (WideRows.Chain.leaf row283x3847l16766)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3847l17766)
 (WideRows.Chain.leaf row283x3847l18766))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3847l19766)
 (WideRows.Chain.leaf row283x3847l20766)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3847l21766)
 (WideRows.Chain.leaf row283x3847l22766))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3847l23766)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3847l24766)
 (WideRows.Chain.leaf row283x3847l25766))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3848 : Span 17 283 3848 3853 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3853 : Span 17 283 3853 3854 :=
  Span.wide (t:=278083584) (p:=92683915) (a:=8735) (b:=26203) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3853l8735)
 (WideRows.Chain.leaf row283x3853l9735))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3853l10735)
 (WideRows.Chain.leaf row283x3853l11735)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3853l12735)
 (WideRows.Chain.leaf row283x3853l13735))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3853l14735)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3853l15735)
 (WideRows.Chain.leaf row283x3853l16735)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3853l17735)
 (WideRows.Chain.leaf row283x3853l18735))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3853l19735)
 (WideRows.Chain.leaf row283x3853l20735)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3853l21735)
 (WideRows.Chain.leaf row283x3853l22735))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3853l23735)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3853l24735)
 (WideRows.Chain.leaf row283x3853l25735))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3854 : Span 17 283 3854 3863 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3863 : Span 17 283 3863 3864 :=
  Span.wide (t:=278805504) (p:=92924465) (a:=8684) (b:=26050) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3863l8684)
 (WideRows.Chain.leaf row283x3863l9684))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3863l10684)
 (WideRows.Chain.leaf row283x3863l11684)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3863l12684)
 (WideRows.Chain.leaf row283x3863l13684))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3863l14684)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3863l15684)
 (WideRows.Chain.leaf row283x3863l16684)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3863l17684)
 (WideRows.Chain.leaf row283x3863l18684))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3863l19684)
 (WideRows.Chain.leaf row283x3863l20684)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3863l21684)
 (WideRows.Chain.leaf row283x3863l22684))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3863l23684)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3863l24684)
 (WideRows.Chain.leaf row283x3863l25684))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3864 : Span 17 283 3864 3889 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3889 : Span 17 283 3889 3890 :=
  Span.wide (t:=280682496) (p:=93549895) (a:=8555) (b:=25664) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3889l8555)
 (WideRows.Chain.leaf row283x3889l9555))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3889l10555)
 (WideRows.Chain.leaf row283x3889l11555)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3889l12555)
 (WideRows.Chain.leaf row283x3889l13555))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3889l14555)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3889l15555)
 (WideRows.Chain.leaf row283x3889l16555)))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3889l17555)
 (WideRows.Chain.leaf row283x3889l18555))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3889l19555)
 (WideRows.Chain.leaf row283x3889l20555)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3889l21555)
 (WideRows.Chain.leaf row283x3889l22555))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3889l23555)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3889l24555)
 (WideRows.Chain.leaf row283x3889l25555))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3890 : Span 17 283 3890 3907 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3907 : Span 17 283 3907 3908 :=
  Span.wide (t:=281981952) (p:=93982885) (a:=8469) (b:=25407) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3907l8469)
 (WideRows.Chain.leaf row283x3907l9469))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3907l10469)
 (WideRows.Chain.leaf row283x3907l11469)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3907l12469)
 (WideRows.Chain.leaf row283x3907l13469))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3907l14469)
 (WideRows.Chain.leaf row283x3907l15469))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3907l16469)
 (WideRows.Chain.leaf row283x3907l17469))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3907l18469)
 (WideRows.Chain.leaf row283x3907l19469)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3907l20469)
 (WideRows.Chain.leaf row283x3907l21469))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3907l22469)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3907l23469)
 (WideRows.Chain.leaf row283x3907l24469))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3908 : Span 17 283 3908 3917 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3917 : Span 17 283 3917 3918 :=
  Span.wide (t:=282703872) (p:=94223435) (a:=8423) (b:=25267) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3917l8423)
 (WideRows.Chain.leaf row283x3917l9423))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3917l10423)
 (WideRows.Chain.leaf row283x3917l11423)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3917l12423)
 (WideRows.Chain.leaf row283x3917l13423))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3917l14423)
 (WideRows.Chain.leaf row283x3917l15423))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3917l16423)
 (WideRows.Chain.leaf row283x3917l17423))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3917l18423)
 (WideRows.Chain.leaf row283x3917l19423)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3917l20423)
 (WideRows.Chain.leaf row283x3917l21423))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3917l22423)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3917l23423)
 (WideRows.Chain.leaf row283x3917l24423))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3918 : Span 17 283 3918 3919 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3919 : Span 17 283 3919 3920 :=
  Span.wide (t:=282848256) (p:=94271545) (a:=8413) (b:=25239) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3919l8413)
 (WideRows.Chain.leaf row283x3919l9413))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3919l10413)
 (WideRows.Chain.leaf row283x3919l11413)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3919l12413)
 (WideRows.Chain.leaf row283x3919l13413))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3919l14413)
 (WideRows.Chain.leaf row283x3919l15413))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3919l16413)
 (WideRows.Chain.leaf row283x3919l17413))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3919l18413)
 (WideRows.Chain.leaf row283x3919l19413)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3919l20413)
 (WideRows.Chain.leaf row283x3919l21413))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3919l22413)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3919l23413)
 (WideRows.Chain.leaf row283x3919l24413))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3920 : Span 17 283 3920 3923 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3923 : Span 17 283 3923 3924 :=
  Span.wide (t:=283137024) (p:=94367765) (a:=8395) (b:=25184) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3923l8395)
 (WideRows.Chain.leaf row283x3923l9395))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3923l10395)
 (WideRows.Chain.leaf row283x3923l11395)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3923l12395)
 (WideRows.Chain.leaf row283x3923l13395))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3923l14395)
 (WideRows.Chain.leaf row283x3923l15395))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3923l16395)
 (WideRows.Chain.leaf row283x3923l17395))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3923l18395)
 (WideRows.Chain.leaf row283x3923l19395)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3923l20395)
 (WideRows.Chain.leaf row283x3923l21395))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3923l22395)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3923l23395)
 (WideRows.Chain.leaf row283x3923l24395))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3924 : Span 17 283 3924 3929 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3929 : Span 17 283 3929 3930 :=
  Span.wide (t:=283570176) (p:=94512095) (a:=8368) (b:=25102) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3929l8368)
 (WideRows.Chain.leaf row283x3929l9368))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3929l10368)
 (WideRows.Chain.leaf row283x3929l11368)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3929l12368)
 (WideRows.Chain.leaf row283x3929l13368))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3929l14368)
 (WideRows.Chain.leaf row283x3929l15368))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3929l16368)
 (WideRows.Chain.leaf row283x3929l17368))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3929l18368)
 (WideRows.Chain.leaf row283x3929l19368)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3929l20368)
 (WideRows.Chain.leaf row283x3929l21368))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3929l22368)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3929l23368)
 (WideRows.Chain.leaf row283x3929l24368))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3930 : Span 17 283 3930 3943 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3943 : Span 17 283 3943 3944 :=
  Span.wide (t:=284580864) (p:=94848865) (a:=8305) (b:=24913) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3943l8305)
 (WideRows.Chain.leaf row283x3943l9305))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3943l10305)
 (WideRows.Chain.leaf row283x3943l11305)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3943l12305)
 (WideRows.Chain.leaf row283x3943l13305))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3943l14305)
 (WideRows.Chain.leaf row283x3943l15305))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3943l16305)
 (WideRows.Chain.leaf row283x3943l17305))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3943l18305)
 (WideRows.Chain.leaf row283x3943l19305)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3943l20305)
 (WideRows.Chain.leaf row283x3943l21305))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3943l22305)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3943l23305)
 (WideRows.Chain.leaf row283x3943l24305))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3944 : Span 17 283 3944 3947 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3947 : Span 17 283 3947 3948 :=
  Span.wide (t:=284869632) (p:=94945085) (a:=8287) (b:=24860) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3947l8287)
 (WideRows.Chain.leaf row283x3947l9287))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3947l10287)
 (WideRows.Chain.leaf row283x3947l11287)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3947l12287)
 (WideRows.Chain.leaf row283x3947l13287))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3947l14287)
 (WideRows.Chain.leaf row283x3947l15287))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3947l16287)
 (WideRows.Chain.leaf row283x3947l17287))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3947l18287)
 (WideRows.Chain.leaf row283x3947l19287)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3947l20287)
 (WideRows.Chain.leaf row283x3947l21287))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3947l22287)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3947l23287)
 (WideRows.Chain.leaf row283x3947l24287))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3948 : Span 17 283 3948 3967 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3967 : Span 17 283 3967 3968 :=
  Span.wide (t:=286313472) (p:=95426185) (a:=8200) (b:=24600) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3967l8200)
 (WideRows.Chain.leaf row283x3967l9200))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3967l10200)
 (WideRows.Chain.leaf row283x3967l11200)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3967l12200)
 (WideRows.Chain.leaf row283x3967l13200))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3967l14200)
 (WideRows.Chain.leaf row283x3967l15200))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3967l16200)
 (WideRows.Chain.leaf row283x3967l17200))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3967l18200)
 (WideRows.Chain.leaf row283x3967l19200)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x3967l20200)
 (WideRows.Chain.leaf row283x3967l21200))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3967l22200)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x3967l23200)
 (WideRows.Chain.leaf row283x3967l24200))))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3968 : Span 17 283 3968 3989 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)

end Conjectures.OddPerfect.ZelinskyZ12Tail283Part3049Part3989
