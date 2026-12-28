import Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.Arithmetic
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3989Part5813.Leaf66
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3989Part5813.Leaf67
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3989Part5813.Leaf68
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3989Part5813.Leaf69
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3989Part5813.Leaf70
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3989Part5813.Leaf71
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3989Part5813.Leaf72
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3989Part5813.Leaf73
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3989Part5813.Leaf74
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3989Part5813.Leaf75
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3989Part5813.Leaf76
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3989Part5813.Leaf77
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3989Part5813.Leaf78
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3989Part5813.Leaf79
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3989Part5813.Leaf80
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3989Part5813.Leaf81
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3989Part5813.Leaf82
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3989Part5813.Leaf83
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3989Part5813.Leaf84
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3989Part5813.Leaf85
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3989Part5813.Leaf86
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3989Part5813.Leaf87
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3989Part5813.Leaf88
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3989Part5813.Leaf89
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3989Part5813.Leaf90
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3989Part5813.Leaf91
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3989Part5813.Leaf92
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3989Part5813.Leaf93
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3989Part5813.Leaf94
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3989Part5813.Leaf95
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part3989Part5813.Leaf96

namespace Conjectures.OddPerfect.ZelinskyZ12Tail283Part3989Part5813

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
theorem piece5113 : Span 17 283 5113 5114 :=
  Span.wide (t:=369045504) (p:=122993215) (a:=5604) (b:=16811) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5113l5604)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5113l6604)
 (WideRows.Chain.leaf row283x5113l7604)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5113l8604)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5113l9604)
 (WideRows.Chain.leaf row283x5113l10604))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5113l11604)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5113l12604)
 (WideRows.Chain.leaf row283x5113l13604)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5113l14604)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5113l15604)
 (WideRows.Chain.leaf row283x5113l16604)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5114 : Span 17 283 5114 5119 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5119 : Span 17 283 5119 5120 :=
  Span.wide (t:=369478656) (p:=123137545) (a:=5597) (b:=16790) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5119l5597)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5119l6597)
 (WideRows.Chain.leaf row283x5119l7597)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5119l8597)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5119l9597)
 (WideRows.Chain.leaf row283x5119l10597))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5119l11597)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5119l12597)
 (WideRows.Chain.leaf row283x5119l13597)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5119l14597)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5119l15597)
 (WideRows.Chain.leaf row283x5119l16597)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5120 : Span 17 283 5120 5147 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5147 : Span 17 283 5147 5148 :=
  Span.wide (t:=371500032) (p:=123811085) (a:=5564) (b:=16690) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5147l5564)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5147l6564)
 (WideRows.Chain.leaf row283x5147l7564)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5147l8564)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5147l9564)
 (WideRows.Chain.leaf row283x5147l10564))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5147l11564)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5147l12564)
 (WideRows.Chain.leaf row283x5147l13564)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5147l14564)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5147l15564)
 (WideRows.Chain.leaf row283x5147l16564)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5148 : Span 17 283 5148 5153 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5153 : Span 17 283 5153 5154 :=
  Span.wide (t:=371933184) (p:=123955415) (a:=5557) (b:=16669) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5153l5557)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5153l6557)
 (WideRows.Chain.leaf row283x5153l7557)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5153l8557)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5153l9557)
 (WideRows.Chain.leaf row283x5153l10557))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5153l11557)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5153l12557)
 (WideRows.Chain.leaf row283x5153l13557)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5153l14557)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5153l15557)
 (WideRows.Chain.leaf row283x5153l16557)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5154 : Span 17 283 5154 5167 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5167 : Span 17 283 5167 5168 :=
  Span.wide (t:=372943872) (p:=124292185) (a:=5541) (b:=16621) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5167l5541)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5167l6541)
 (WideRows.Chain.leaf row283x5167l7541)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5167l8541)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5167l9541)
 (WideRows.Chain.leaf row283x5167l10541))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5167l11541)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5167l12541)
 (WideRows.Chain.leaf row283x5167l13541)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5167l14541)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5167l15541)
 (WideRows.Chain.leaf row283x5167l16541)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5168 : Span 17 283 5168 5179 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5179 : Span 17 283 5179 5180 :=
  Span.wide (t:=373810176) (p:=124580845) (a:=5527) (b:=16580) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5179l5527)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5179l6527)
 (WideRows.Chain.leaf row283x5179l7527)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5179l8527)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5179l9527)
 (WideRows.Chain.leaf row283x5179l10527))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5179l11527)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5179l12527)
 (WideRows.Chain.leaf row283x5179l13527)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5179l14527)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5179l15527)
 (WideRows.Chain.leaf row283x5179l16527)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5180 : Span 17 283 5180 5189 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5189 : Span 17 283 5189 5190 :=
  Span.wide (t:=374532096) (p:=124821395) (a:=5516) (b:=16546) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5189l5516)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5189l6516)
 (WideRows.Chain.leaf row283x5189l7516)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5189l8516)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5189l9516)
 (WideRows.Chain.leaf row283x5189l10516))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5189l11516)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5189l12516)
 (WideRows.Chain.leaf row283x5189l13516)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5189l14516)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5189l15516)
 (WideRows.Chain.leaf row283x5189l16516)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5190 : Span 17 283 5190 5197 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5197 : Span 17 283 5197 5198 :=
  Span.wide (t:=375109632) (p:=125013835) (a:=5507) (b:=16519) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5197l5507)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5197l6507)
 (WideRows.Chain.leaf row283x5197l7507)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5197l8507)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5197l9507)
 (WideRows.Chain.leaf row283x5197l10507))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5197l11507)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5197l12507)
 (WideRows.Chain.leaf row283x5197l13507)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5197l14507)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5197l15507)
 (WideRows.Chain.leaf row283x5197l16507)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5198 : Span 17 283 5198 5209 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5209 : Span 17 283 5209 5210 :=
  Span.wide (t:=375975936) (p:=125302495) (a:=5493) (b:=16478) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5209l5493)
 (WideRows.Chain.leaf row283x5209l6493))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5209l7493)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5209l8493)
 (WideRows.Chain.leaf row283x5209l9493))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5209l10493)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5209l11493)
 (WideRows.Chain.leaf row283x5209l12493)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5209l13493)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5209l14493)
 (WideRows.Chain.leaf row283x5209l15493)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5210 : Span 17 283 5210 5227 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5227 : Span 17 283 5227 5228 :=
  Span.wide (t:=377275392) (p:=125735485) (a:=5473) (b:=16419) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5227l5473)
 (WideRows.Chain.leaf row283x5227l6473))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5227l7473)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5227l8473)
 (WideRows.Chain.leaf row283x5227l9473))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5227l10473)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5227l11473)
 (WideRows.Chain.leaf row283x5227l12473)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5227l13473)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5227l14473)
 (WideRows.Chain.leaf row283x5227l15473)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5228 : Span 17 283 5228 5233 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5233 : Span 17 283 5233 5234 :=
  Span.wide (t:=377708544) (p:=125879815) (a:=5467) (b:=16399) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5233l5467)
 (WideRows.Chain.leaf row283x5233l6467))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5233l7467)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5233l8467)
 (WideRows.Chain.leaf row283x5233l9467))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5233l10467)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5233l11467)
 (WideRows.Chain.leaf row283x5233l12467)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5233l13467)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5233l14467)
 (WideRows.Chain.leaf row283x5233l15467)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5234 : Span 17 283 5234 5273 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5273 : Span 17 283 5273 5274 :=
  Span.wide (t:=380596224) (p:=126842015) (a:=5424) (b:=16270) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5273l5424)
 (WideRows.Chain.leaf row283x5273l6424))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5273l7424)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5273l8424)
 (WideRows.Chain.leaf row283x5273l9424))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5273l10424)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5273l11424)
 (WideRows.Chain.leaf row283x5273l12424)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5273l13424)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5273l14424)
 (WideRows.Chain.leaf row283x5273l15424)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5274 : Span 17 283 5274 5279 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5279 : Span 17 283 5279 5280 :=
  Span.wide (t:=381029376) (p:=126986345) (a:=5417) (b:=16251) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5279l5417)
 (WideRows.Chain.leaf row283x5279l6417))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5279l7417)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5279l8417)
 (WideRows.Chain.leaf row283x5279l9417))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5279l10417)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5279l11417)
 (WideRows.Chain.leaf row283x5279l12417)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5279l13417)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5279l14417)
 (WideRows.Chain.leaf row283x5279l15417)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5280 : Span 17 283 5280 5297 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5297 : Span 17 283 5297 5298 :=
  Span.wide (t:=382328832) (p:=127419335) (a:=5399) (b:=16195) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5297l5399)
 (WideRows.Chain.leaf row283x5297l6399))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5297l7399)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5297l8399)
 (WideRows.Chain.leaf row283x5297l9399))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5297l10399)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5297l11399)
 (WideRows.Chain.leaf row283x5297l12399)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5297l13399)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5297l14399)
 (WideRows.Chain.leaf row283x5297l15399)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5298 : Span 17 283 5298 5303 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5303 : Span 17 283 5303 5304 :=
  Span.wide (t:=382761984) (p:=127563665) (a:=5392) (b:=16176) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5303l5392)
 (WideRows.Chain.leaf row283x5303l6392))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5303l7392)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5303l8392)
 (WideRows.Chain.leaf row283x5303l9392))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5303l10392)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5303l11392)
 (WideRows.Chain.leaf row283x5303l12392)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5303l13392)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5303l14392)
 (WideRows.Chain.leaf row283x5303l15392)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5304 : Span 17 283 5304 5309 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5309 : Span 17 283 5309 5310 :=
  Span.wide (t:=383195136) (p:=127707995) (a:=5386) (b:=16157) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5309l5386)
 (WideRows.Chain.leaf row283x5309l6386))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5309l7386)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5309l8386)
 (WideRows.Chain.leaf row283x5309l9386))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5309l10386)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5309l11386)
 (WideRows.Chain.leaf row283x5309l12386)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5309l13386)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5309l14386)
 (WideRows.Chain.leaf row283x5309l15386)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5310 : Span 17 283 5310 5323 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5323 : Span 17 283 5323 5324 :=
  Span.wide (t:=384205824) (p:=128044765) (a:=5372) (b:=16114) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5323l5372)
 (WideRows.Chain.leaf row283x5323l6372))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5323l7372)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5323l8372)
 (WideRows.Chain.leaf row283x5323l9372))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5323l10372)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5323l11372)
 (WideRows.Chain.leaf row283x5323l12372)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5323l13372)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5323l14372)
 (WideRows.Chain.leaf row283x5323l15372)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5324 : Span 17 283 5324 5333 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5333 : Span 17 283 5333 5334 :=
  Span.wide (t:=384927744) (p:=128285315) (a:=5362) (b:=16084) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5333l5362)
 (WideRows.Chain.leaf row283x5333l6362))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5333l7362)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5333l8362)
 (WideRows.Chain.leaf row283x5333l9362))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5333l10362)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5333l11362)
 (WideRows.Chain.leaf row283x5333l12362)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5333l13362)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5333l14362)
 (WideRows.Chain.leaf row283x5333l15362)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5334 : Span 17 283 5334 5347 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5347 : Span 17 283 5347 5348 :=
  Span.wide (t:=385938432) (p:=128622085) (a:=5348) (b:=16042) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5347l5348)
 (WideRows.Chain.leaf row283x5347l6348))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5347l7348)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5347l8348)
 (WideRows.Chain.leaf row283x5347l9348))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5347l10348)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5347l11348)
 (WideRows.Chain.leaf row283x5347l12348)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5347l13348)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5347l14348)
 (WideRows.Chain.leaf row283x5347l15348)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5348 : Span 17 283 5348 5387 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5387 : Span 17 283 5387 5388 :=
  Span.wide (t:=388826112) (p:=129584285) (a:=5388) (b:=15924) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5387l5388)
 (WideRows.Chain.leaf row283x5387l6388))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5387l7388)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5387l8388)
 (WideRows.Chain.leaf row283x5387l9388))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5387l10388)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5387l11388)
 (WideRows.Chain.leaf row283x5387l12388)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5387l13388)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5387l14388)
 (WideRows.Chain.leaf row283x5387l15388)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5388 : Span 17 283 5388 5393 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5393 : Span 17 283 5393 5394 :=
  Span.wide (t:=389259264) (p:=129728615) (a:=5394) (b:=15906) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5393l5394)
 (WideRows.Chain.leaf row283x5393l6394))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5393l7394)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5393l8394)
 (WideRows.Chain.leaf row283x5393l9394))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5393l10394)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5393l11394)
 (WideRows.Chain.leaf row283x5393l12394)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5393l13394)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5393l14394)
 (WideRows.Chain.leaf row283x5393l15394)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5394 : Span 17 283 5394 5399 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5399 : Span 17 283 5399 5400 :=
  Span.wide (t:=389692416) (p:=129872945) (a:=5400) (b:=15889) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5399l5400)
 (WideRows.Chain.leaf row283x5399l6400))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5399l7400)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5399l8400)
 (WideRows.Chain.leaf row283x5399l9400))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5399l10400)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5399l11400)
 (WideRows.Chain.leaf row283x5399l12400)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5399l13400)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5399l14400)
 (WideRows.Chain.leaf row283x5399l15400)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5400 : Span 17 283 5400 5413 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5413 : Span 17 283 5413 5414 :=
  Span.wide (t:=390703104) (p:=130209715) (a:=5414) (b:=15849) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5413l5414)
 (WideRows.Chain.leaf row283x5413l6414))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5413l7414)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5413l8414)
 (WideRows.Chain.leaf row283x5413l9414))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5413l10414)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5413l11414)
 (WideRows.Chain.leaf row283x5413l12414)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5413l13414)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5413l14414)
 (WideRows.Chain.leaf row283x5413l15414)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5414 : Span 17 283 5414 5417 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5417 : Span 17 283 5417 5418 :=
  Span.wide (t:=390991872) (p:=130305935) (a:=5418) (b:=15837) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5417l5418)
 (WideRows.Chain.leaf row283x5417l6418))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5417l7418)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5417l8418)
 (WideRows.Chain.leaf row283x5417l9418))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5417l10418)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5417l11418)
 (WideRows.Chain.leaf row283x5417l12418)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5417l13418)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5417l14418)
 (WideRows.Chain.leaf row283x5417l15418)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5418 : Span 17 283 5418 5419 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5419 : Span 17 283 5419 5420 :=
  Span.wide (t:=391136256) (p:=130354045) (a:=5420) (b:=15831) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5419l5420)
 (WideRows.Chain.leaf row283x5419l6420))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5419l7420)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5419l8420)
 (WideRows.Chain.leaf row283x5419l9420))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5419l10420)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5419l11420)
 (WideRows.Chain.leaf row283x5419l12420)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5419l13420)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5419l14420)
 (WideRows.Chain.leaf row283x5419l15420)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5420 : Span 17 283 5420 5437 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5437 : Span 17 283 5437 5438 :=
  Span.wide (t:=392435712) (p:=130787035) (a:=5438) (b:=15781) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5437l5438)
 (WideRows.Chain.leaf row283x5437l6438))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5437l7438)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5437l8438)
 (WideRows.Chain.leaf row283x5437l9438))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5437l10438)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5437l11438)
 (WideRows.Chain.leaf row283x5437l12438)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5437l13438)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5437l14438)
 (WideRows.Chain.leaf row283x5437l15438)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5438 : Span 17 283 5438 5443 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5443 : Span 17 283 5443 5444 :=
  Span.wide (t:=392868864) (p:=130931365) (a:=5444) (b:=15764) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5443l5444)
 (WideRows.Chain.leaf row283x5443l6444))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5443l7444)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5443l8444)
 (WideRows.Chain.leaf row283x5443l9444))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5443l10444)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5443l11444)
 (WideRows.Chain.leaf row283x5443l12444)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5443l13444)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5443l14444)
 (WideRows.Chain.leaf row283x5443l15444)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5444 : Span 17 283 5444 5449 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5449 : Span 17 283 5449 5450 :=
  Span.wide (t:=393302016) (p:=131075695) (a:=5450) (b:=15747) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5449l5450)
 (WideRows.Chain.leaf row283x5449l6450))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5449l7450)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5449l8450)
 (WideRows.Chain.leaf row283x5449l9450))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5449l10450)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5449l11450)
 (WideRows.Chain.leaf row283x5449l12450)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5449l13450)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5449l14450)
 (WideRows.Chain.leaf row283x5449l15450)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5450 : Span 17 283 5450 5477 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5477 : Span 17 283 5477 5478 :=
  Span.wide (t:=395323392) (p:=131749235) (a:=5478) (b:=15670) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5477l5478)
 (WideRows.Chain.leaf row283x5477l6478))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5477l7478)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5477l8478)
 (WideRows.Chain.leaf row283x5477l9478))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5477l10478)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5477l11478)
 (WideRows.Chain.leaf row283x5477l12478)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5477l13478)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5477l14478)
 (WideRows.Chain.leaf row283x5477l15478)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5478 : Span 17 283 5478 5479 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5479 : Span 17 283 5479 5480 :=
  Span.wide (t:=395467776) (p:=131797345) (a:=5480) (b:=15664) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5479l5480)
 (WideRows.Chain.leaf row283x5479l6480))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5479l7480)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5479l8480)
 (WideRows.Chain.leaf row283x5479l9480))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5479l10480)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5479l11480)
 (WideRows.Chain.leaf row283x5479l12480)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5479l13480)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5479l14480)
 (WideRows.Chain.leaf row283x5479l15480)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5480 : Span 17 283 5480 5483 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5483 : Span 17 283 5483 5484 :=
  Span.wide (t:=395756544) (p:=131893565) (a:=5484) (b:=15654) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5483l5484)
 (WideRows.Chain.leaf row283x5483l6484))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5483l7484)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5483l8484)
 (WideRows.Chain.leaf row283x5483l9484))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5483l10484)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5483l11484)
 (WideRows.Chain.leaf row283x5483l12484)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5483l13484)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5483l14484)
 (WideRows.Chain.leaf row283x5483l15484)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5484 : Span 17 283 5484 5503 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5503 : Span 17 283 5503 5504 :=
  Span.wide (t:=397200384) (p:=132374665) (a:=5504) (b:=15600) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5503l5504)
 (WideRows.Chain.leaf row283x5503l6504))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5503l7504)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5503l8504)
 (WideRows.Chain.leaf row283x5503l9504))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5503l10504)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5503l11504)
 (WideRows.Chain.leaf row283x5503l12504)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5503l13504)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5503l14504)
 (WideRows.Chain.leaf row283x5503l15504)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5504 : Span 17 283 5504 5507 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5507 : Span 17 283 5507 5508 :=
  Span.wide (t:=397489152) (p:=132470885) (a:=5508) (b:=15589) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5507l5508)
 (WideRows.Chain.leaf row283x5507l6508))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5507l7508)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5507l8508)
 (WideRows.Chain.leaf row283x5507l9508))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5507l10508)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5507l11508)
 (WideRows.Chain.leaf row283x5507l12508)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5507l13508)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5507l14508)
 (WideRows.Chain.leaf row283x5507l15508)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5508 : Span 17 283 5508 5519 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5519 : Span 17 283 5519 5520 :=
  Span.wide (t:=398355456) (p:=132759545) (a:=5520) (b:=15557) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5519l5520)
 (WideRows.Chain.leaf row283x5519l6520))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5519l7520)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5519l8520)
 (WideRows.Chain.leaf row283x5519l9520))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5519l10520)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5519l11520)
 (WideRows.Chain.leaf row283x5519l12520)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5519l13520)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5519l14520)
 (WideRows.Chain.leaf row283x5519l15520)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5520 : Span 17 283 5520 5527 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5527 : Span 17 283 5527 5528 :=
  Span.wide (t:=398932992) (p:=132951985) (a:=5528) (b:=15536) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5527l5528)
 (WideRows.Chain.leaf row283x5527l6528))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5527l7528)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5527l8528)
 (WideRows.Chain.leaf row283x5527l9528))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5527l10528)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5527l11528)
 (WideRows.Chain.leaf row283x5527l12528)))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5527l13528)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5527l14528)
 (WideRows.Chain.leaf row283x5527l15528)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5528 : Span 17 283 5528 5557 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5557 : Span 17 283 5557 5558 :=
  Span.wide (t:=401098752) (p:=133673635) (a:=5558) (b:=15458) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5557l5558)
 (WideRows.Chain.leaf row283x5557l6558))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5557l7558)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5557l8558)
 (WideRows.Chain.leaf row283x5557l9558))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5557l10558)
 (WideRows.Chain.leaf row283x5557l11558))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5557l12558)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5557l13558)
 (WideRows.Chain.leaf row283x5557l14558)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5558 : Span 17 283 5558 5563 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5563 : Span 17 283 5563 5564 :=
  Span.wide (t:=401531904) (p:=133817965) (a:=5564) (b:=15442) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5563l5564)
 (WideRows.Chain.leaf row283x5563l6564))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5563l7564)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5563l8564)
 (WideRows.Chain.leaf row283x5563l9564))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5563l10564)
 (WideRows.Chain.leaf row283x5563l11564))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5563l12564)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5563l13564)
 (WideRows.Chain.leaf row283x5563l14564)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5564 : Span 17 283 5564 5569 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5569 : Span 17 283 5569 5570 :=
  Span.wide (t:=401965056) (p:=133962295) (a:=5570) (b:=15427) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5569l5570)
 (WideRows.Chain.leaf row283x5569l6570))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5569l7570)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5569l8570)
 (WideRows.Chain.leaf row283x5569l9570))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5569l10570)
 (WideRows.Chain.leaf row283x5569l11570))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5569l12570)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5569l13570)
 (WideRows.Chain.leaf row283x5569l14570)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5570 : Span 17 283 5570 5573 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5573 : Span 17 283 5573 5574 :=
  Span.wide (t:=402253824) (p:=134058515) (a:=5574) (b:=15417) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5573l5574)
 (WideRows.Chain.leaf row283x5573l6574))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5573l7574)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5573l8574)
 (WideRows.Chain.leaf row283x5573l9574))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5573l10574)
 (WideRows.Chain.leaf row283x5573l11574))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5573l12574)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5573l13574)
 (WideRows.Chain.leaf row283x5573l14574)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5574 : Span 17 283 5574 5623 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5623 : Span 17 283 5623 5624 :=
  Span.wide (t:=405863424) (p:=135261265) (a:=5624) (b:=15291) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5623l5624)
 (WideRows.Chain.leaf row283x5623l6624))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5623l7624)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5623l8624)
 (WideRows.Chain.leaf row283x5623l9624))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5623l10624)
 (WideRows.Chain.leaf row283x5623l11624))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5623l12624)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5623l13624)
 (WideRows.Chain.leaf row283x5623l14624)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5624 : Span 17 283 5624 5639 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5639 : Span 17 283 5639 5640 :=
  Span.wide (t:=407018496) (p:=135646145) (a:=5640) (b:=15252) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5639l5640)
 (WideRows.Chain.leaf row283x5639l6640))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5639l7640)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5639l8640)
 (WideRows.Chain.leaf row283x5639l9640))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5639l10640)
 (WideRows.Chain.leaf row283x5639l11640))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5639l12640)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5639l13640)
 (WideRows.Chain.leaf row283x5639l14640)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5640 : Span 17 283 5640 5647 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5647 : Span 17 283 5647 5648 :=
  Span.wide (t:=407596032) (p:=135838585) (a:=5648) (b:=15233) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5647l5648)
 (WideRows.Chain.leaf row283x5647l6648))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5647l7648)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5647l8648)
 (WideRows.Chain.leaf row283x5647l9648))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5647l10648)
 (WideRows.Chain.leaf row283x5647l11648))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5647l12648)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5647l13648)
 (WideRows.Chain.leaf row283x5647l14648)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5648 : Span 17 283 5648 5653 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5653 : Span 17 283 5653 5654 :=
  Span.wide (t:=408029184) (p:=135982915) (a:=5654) (b:=15218) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5653l5654)
 (WideRows.Chain.leaf row283x5653l6654))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5653l7654)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5653l8654)
 (WideRows.Chain.leaf row283x5653l9654))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5653l10654)
 (WideRows.Chain.leaf row283x5653l11654))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5653l12654)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5653l13654)
 (WideRows.Chain.leaf row283x5653l14654)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5654 : Span 17 283 5654 5657 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5657 : Span 17 283 5657 5658 :=
  Span.wide (t:=408317952) (p:=136079135) (a:=5658) (b:=15208) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5657l5658)
 (WideRows.Chain.leaf row283x5657l6658))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5657l7658)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5657l8658)
 (WideRows.Chain.leaf row283x5657l9658))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5657l10658)
 (WideRows.Chain.leaf row283x5657l11658))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5657l12658)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5657l13658)
 (WideRows.Chain.leaf row283x5657l14658)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5658 : Span 17 283 5658 5659 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5659 : Span 17 283 5659 5660 :=
  Span.wide (t:=408462336) (p:=136127245) (a:=5660) (b:=15204) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5659l5660)
 (WideRows.Chain.leaf row283x5659l6660))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5659l7660)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5659l8660)
 (WideRows.Chain.leaf row283x5659l9660))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5659l10660)
 (WideRows.Chain.leaf row283x5659l11660))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5659l12660)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5659l13660)
 (WideRows.Chain.leaf row283x5659l14660)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5660 : Span 17 283 5660 5669 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5669 : Span 17 283 5669 5670 :=
  Span.wide (t:=409184256) (p:=136367795) (a:=5670) (b:=15180) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5669l5670)
 (WideRows.Chain.leaf row283x5669l6670))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5669l7670)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5669l8670)
 (WideRows.Chain.leaf row283x5669l9670))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5669l10670)
 (WideRows.Chain.leaf row283x5669l11670))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5669l12670)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5669l13670)
 (WideRows.Chain.leaf row283x5669l14670)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5670 : Span 17 283 5670 5683 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5683 : Span 17 283 5683 5684 :=
  Span.wide (t:=410194944) (p:=136704565) (a:=5684) (b:=15146) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5683l5684)
 (WideRows.Chain.leaf row283x5683l6684))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5683l7684)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5683l8684)
 (WideRows.Chain.leaf row283x5683l9684))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5683l10684)
 (WideRows.Chain.leaf row283x5683l11684))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5683l12684)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5683l13684)
 (WideRows.Chain.leaf row283x5683l14684)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5684 : Span 17 283 5684 5689 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5689 : Span 17 283 5689 5690 :=
  Span.wide (t:=410628096) (p:=136848895) (a:=5690) (b:=15132) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5689l5690)
 (WideRows.Chain.leaf row283x5689l6690))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5689l7690)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5689l8690)
 (WideRows.Chain.leaf row283x5689l9690))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5689l10690)
 (WideRows.Chain.leaf row283x5689l11690))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5689l12690)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5689l13690)
 (WideRows.Chain.leaf row283x5689l14690)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5690 : Span 17 283 5690 5693 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5693 : Span 17 283 5693 5694 :=
  Span.wide (t:=410916864) (p:=136945115) (a:=5694) (b:=15123) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5693l5694)
 (WideRows.Chain.leaf row283x5693l6694))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5693l7694)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5693l8694)
 (WideRows.Chain.leaf row283x5693l9694))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5693l10694)
 (WideRows.Chain.leaf row283x5693l11694))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5693l12694)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5693l13694)
 (WideRows.Chain.leaf row283x5693l14694)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5694 : Span 17 283 5694 5717 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5717 : Span 17 283 5717 5718 :=
  Span.wide (t:=412649472) (p:=137522435) (a:=5718) (b:=15067) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5717l5718)
 (WideRows.Chain.leaf row283x5717l6718))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5717l7718)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5717l8718)
 (WideRows.Chain.leaf row283x5717l9718))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5717l10718)
 (WideRows.Chain.leaf row283x5717l11718))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5717l12718)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5717l13718)
 (WideRows.Chain.leaf row283x5717l14718)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5718 : Span 17 283 5718 5737 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5737 : Span 17 283 5737 5738 :=
  Span.wide (t:=414093312) (p:=138003535) (a:=5738) (b:=15021) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5737l5738)
 (WideRows.Chain.leaf row283x5737l6738))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5737l7738)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5737l8738)
 (WideRows.Chain.leaf row283x5737l9738))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5737l10738)
 (WideRows.Chain.leaf row283x5737l11738))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5737l12738)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5737l13738)
 (WideRows.Chain.leaf row283x5737l14738)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5738 : Span 17 283 5738 5743 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5743 : Span 17 283 5743 5744 :=
  Span.wide (t:=414526464) (p:=138147865) (a:=5744) (b:=15007) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5743l5744)
 (WideRows.Chain.leaf row283x5743l6744))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5743l7744)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5743l8744)
 (WideRows.Chain.leaf row283x5743l9744))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5743l10744)
 (WideRows.Chain.leaf row283x5743l11744))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5743l12744)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5743l13744)
 (WideRows.Chain.leaf row283x5743l14744)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5744 : Span 17 283 5744 5749 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5749 : Span 17 283 5749 5750 :=
  Span.wide (t:=414959616) (p:=138292195) (a:=5750) (b:=14993) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5749l5750)
 (WideRows.Chain.leaf row283x5749l6750))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5749l7750)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5749l8750)
 (WideRows.Chain.leaf row283x5749l9750))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5749l10750)
 (WideRows.Chain.leaf row283x5749l11750))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5749l12750)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5749l13750)
 (WideRows.Chain.leaf row283x5749l14750)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5750 : Span 17 283 5750 5779 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5779 : Span 17 283 5779 5780 :=
  Span.wide (t:=417125376) (p:=139013845) (a:=5780) (b:=14926) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5779l5780)
 (WideRows.Chain.leaf row283x5779l6780))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5779l7780)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5779l8780)
 (WideRows.Chain.leaf row283x5779l9780))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5779l10780)
 (WideRows.Chain.leaf row283x5779l11780))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5779l12780)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5779l13780)
 (WideRows.Chain.leaf row283x5779l14780)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5780 : Span 17 283 5780 5783 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5783 : Span 17 283 5783 5784 :=
  Span.wide (t:=417414144) (p:=139110065) (a:=5784) (b:=14917) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5783l5784)
 (WideRows.Chain.leaf row283x5783l6784))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5783l7784)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5783l8784)
 (WideRows.Chain.leaf row283x5783l9784))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5783l10784)
 (WideRows.Chain.leaf row283x5783l11784))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5783l12784)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5783l13784)
 (WideRows.Chain.leaf row283x5783l14784)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5784 : Span 17 283 5784 5807 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5807 : Span 17 283 5807 5808 :=
  Span.wide (t:=419146752) (p:=139687385) (a:=5808) (b:=14864) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5807l5808)
 (WideRows.Chain.leaf row283x5807l6808))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5807l7808)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5807l8808)
 (WideRows.Chain.leaf row283x5807l9808))))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row283x5807l10808)
 (WideRows.Chain.leaf row283x5807l11808))
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5807l12808)
 (WideRows.Chain.join (WideRows.Chain.leaf row283x5807l13808)
 (WideRows.Chain.leaf row283x5807l14808)))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5808 : Span 17 283 5808 5813 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)

end Conjectures.OddPerfect.ZelinskyZ12Tail283Part3989Part5813
