import Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.Arithmetic
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf100
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf101
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf102
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf103
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf104
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf61
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf62
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf63
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf64
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf65
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf66
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf67
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf68
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf69
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf70
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf71
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf72
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf73
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf74
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf75
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf76
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf77
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf78
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf79
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf80
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf81
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf82
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf83
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf84
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf85
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf86
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf87
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf88
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf89
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf90
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf91
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf92
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf93
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf94
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf95
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf96
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf97
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf98
import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061.Leaf99

namespace Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061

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
theorem piece4219 : Span 17 293 4219 4220 :=
  Span.wide (t:=315303936) (p:=105074195) (a:=4220) (b:=11628) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4219l4220)
 (WideRows.Chain.leaf row293x4219l5220))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4219l6220)
 (WideRows.Chain.leaf row293x4219l7220)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4219l8220)
 (WideRows.Chain.leaf row293x4219l9220))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4219l10220)
 (WideRows.Chain.leaf row293x4219l11220))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4220 : Span 17 293 4220 4229 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4229 : Span 17 293 4229 4230 :=
  Span.wide (t:=316051456) (p:=105323245) (a:=4230) (b:=11603) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4229l4230)
 (WideRows.Chain.leaf row293x4229l5230))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4229l6230)
 (WideRows.Chain.leaf row293x4229l7230)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4229l8230)
 (WideRows.Chain.leaf row293x4229l9230))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4229l10230)
 (WideRows.Chain.leaf row293x4229l11230))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4230 : Span 17 293 4230 4243 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4243 : Span 17 293 4243 4244 :=
  Span.wide (t:=317097984) (p:=105671915) (a:=4244) (b:=11568) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4243l4244)
 (WideRows.Chain.leaf row293x4243l5244))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4243l6244)
 (WideRows.Chain.leaf row293x4243l7244)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4243l8244)
 (WideRows.Chain.leaf row293x4243l9244))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4243l10244)
 (WideRows.Chain.leaf row293x4243l11244))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4244 : Span 17 293 4244 4253 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4253 : Span 17 293 4253 4254 :=
  Span.wide (t:=317845504) (p:=105920965) (a:=4254) (b:=11543) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4253l4254)
 (WideRows.Chain.leaf row293x4253l5254))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4253l6254)
 (WideRows.Chain.leaf row293x4253l7254)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4253l8254)
 (WideRows.Chain.leaf row293x4253l9254))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4253l10254)
 (WideRows.Chain.leaf row293x4253l11254))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4254 : Span 17 293 4254 4259 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4259 : Span 17 293 4259 4260 :=
  Span.wide (t:=318294016) (p:=106070395) (a:=4260) (b:=11529) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4259l4260)
 (WideRows.Chain.leaf row293x4259l5260))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4259l6260)
 (WideRows.Chain.leaf row293x4259l7260)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4259l8260)
 (WideRows.Chain.leaf row293x4259l9260))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4259l10260)
 (WideRows.Chain.leaf row293x4259l11260))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4260 : Span 17 293 4260 4273 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4273 : Span 17 293 4273 4274 :=
  Span.wide (t:=319340544) (p:=106419065) (a:=4274) (b:=11495) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4273l4274)
 (WideRows.Chain.leaf row293x4273l5274))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4273l6274)
 (WideRows.Chain.leaf row293x4273l7274)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4273l8274)
 (WideRows.Chain.leaf row293x4273l9274))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4273l10274)
 (WideRows.Chain.leaf row293x4273l11274))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4274 : Span 17 293 4274 4283 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4283 : Span 17 293 4283 4284 :=
  Span.wide (t:=320088064) (p:=106668115) (a:=4284) (b:=11471) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4283l4284)
 (WideRows.Chain.leaf row293x4283l5284))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4283l6284)
 (WideRows.Chain.leaf row293x4283l7284)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4283l8284)
 (WideRows.Chain.leaf row293x4283l9284))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4283l10284)
 (WideRows.Chain.leaf row293x4283l11284))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4284 : Span 17 293 4284 4289 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4289 : Span 17 293 4289 4290 :=
  Span.wide (t:=320536576) (p:=106817545) (a:=4290) (b:=11456) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4289l4290)
 (WideRows.Chain.leaf row293x4289l5290))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4289l6290)
 (WideRows.Chain.leaf row293x4289l7290)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4289l8290)
 (WideRows.Chain.leaf row293x4289l9290))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4289l10290)
 (WideRows.Chain.leaf row293x4289l11290))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4290 : Span 17 293 4290 4297 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4297 : Span 17 293 4297 4298 :=
  Span.wide (t:=321134592) (p:=107016785) (a:=4298) (b:=11437) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4297l4298)
 (WideRows.Chain.leaf row293x4297l5298))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4297l6298)
 (WideRows.Chain.leaf row293x4297l7298)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4297l8298)
 (WideRows.Chain.leaf row293x4297l9298))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4297l10298)
 (WideRows.Chain.leaf row293x4297l11298))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4298 : Span 17 293 4298 4327 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4327 : Span 17 293 4327 4328 :=
  Span.wide (t:=323377152) (p:=107763935) (a:=4328) (b:=11367) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4327l4328)
 (WideRows.Chain.leaf row293x4327l5328))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4327l6328)
 (WideRows.Chain.leaf row293x4327l7328)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4327l8328)
 (WideRows.Chain.leaf row293x4327l9328))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4327l10328)
 (WideRows.Chain.leaf row293x4327l11328))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4328 : Span 17 293 4328 4337 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4337 : Span 17 293 4337 4338 :=
  Span.wide (t:=324124672) (p:=108012985) (a:=4338) (b:=11345) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4337l4338)
 (WideRows.Chain.leaf row293x4337l5338))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4337l6338)
 (WideRows.Chain.leaf row293x4337l7338)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4337l8338)
 (WideRows.Chain.leaf row293x4337l9338))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4337l10338)
 (WideRows.Chain.leaf row293x4337l11338))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4338 : Span 17 293 4338 4339 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4339 : Span 17 293 4339 4340 :=
  Span.wide (t:=324274176) (p:=108062795) (a:=4340) (b:=11340) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4339l4340)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4339l5340)
 (WideRows.Chain.leaf row293x4339l6340)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4339l7340)
 (WideRows.Chain.leaf row293x4339l8340))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4339l9340)
 (WideRows.Chain.leaf row293x4339l10340))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4340 : Span 17 293 4340 4349 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4349 : Span 17 293 4349 4350 :=
  Span.wide (t:=325021696) (p:=108311845) (a:=4350) (b:=11317) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4349l4350)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4349l5350)
 (WideRows.Chain.leaf row293x4349l6350)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4349l7350)
 (WideRows.Chain.leaf row293x4349l8350))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4349l9350)
 (WideRows.Chain.leaf row293x4349l10350))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4350 : Span 17 293 4350 4357 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4357 : Span 17 293 4357 4358 :=
  Span.wide (t:=325619712) (p:=108511085) (a:=4358) (b:=11299) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4357l4358)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4357l5358)
 (WideRows.Chain.leaf row293x4357l6358)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4357l7358)
 (WideRows.Chain.leaf row293x4357l8358))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4357l9358)
 (WideRows.Chain.leaf row293x4357l10358))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4358 : Span 17 293 4358 4363 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4363 : Span 17 293 4363 4364 :=
  Span.wide (t:=326068224) (p:=108660515) (a:=4364) (b:=11286) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4363l4364)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4363l5364)
 (WideRows.Chain.leaf row293x4363l6364)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4363l7364)
 (WideRows.Chain.leaf row293x4363l8364))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4363l9364)
 (WideRows.Chain.leaf row293x4363l10364))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4364 : Span 17 293 4364 4373 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4373 : Span 17 293 4373 4374 :=
  Span.wide (t:=326815744) (p:=108909565) (a:=4374) (b:=11264) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4373l4374)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4373l5374)
 (WideRows.Chain.leaf row293x4373l6374)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4373l7374)
 (WideRows.Chain.leaf row293x4373l8374))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4373l9374)
 (WideRows.Chain.leaf row293x4373l10374))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4374 : Span 17 293 4374 4397 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4397 : Span 17 293 4397 4398 :=
  Span.wide (t:=328609792) (p:=109507285) (a:=4398) (b:=11211) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4397l4398)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4397l5398)
 (WideRows.Chain.leaf row293x4397l6398)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4397l7398)
 (WideRows.Chain.leaf row293x4397l8398))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4397l9398)
 (WideRows.Chain.leaf row293x4397l10398))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4398 : Span 17 293 4398 4409 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4409 : Span 17 293 4409 4410 :=
  Span.wide (t:=329506816) (p:=109806145) (a:=4410) (b:=11185) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4409l4410)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4409l5410)
 (WideRows.Chain.leaf row293x4409l6410)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4409l7410)
 (WideRows.Chain.leaf row293x4409l8410))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4409l9410)
 (WideRows.Chain.leaf row293x4409l10410))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4410 : Span 17 293 4410 4423 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4423 : Span 17 293 4423 4424 :=
  Span.wide (t:=330553344) (p:=110154815) (a:=4424) (b:=11155) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4423l4424)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4423l5424)
 (WideRows.Chain.leaf row293x4423l6424)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4423l7424)
 (WideRows.Chain.leaf row293x4423l8424))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4423l9424)
 (WideRows.Chain.leaf row293x4423l10424))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4424 : Span 17 293 4424 4447 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4447 : Span 17 293 4447 4448 :=
  Span.wide (t:=332347392) (p:=110752535) (a:=4448) (b:=11105) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4447l4448)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4447l5448)
 (WideRows.Chain.leaf row293x4447l6448)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4447l7448)
 (WideRows.Chain.leaf row293x4447l8448))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4447l9448)
 (WideRows.Chain.leaf row293x4447l10448))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4448 : Span 17 293 4448 4457 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4457 : Span 17 293 4457 4458 :=
  Span.wide (t:=333094912) (p:=111001585) (a:=4458) (b:=11084) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4457l4458)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4457l5458)
 (WideRows.Chain.leaf row293x4457l6458)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4457l7458)
 (WideRows.Chain.leaf row293x4457l8458))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4457l9458)
 (WideRows.Chain.leaf row293x4457l10458))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4458 : Span 17 293 4458 4463 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4463 : Span 17 293 4463 4464 :=
  Span.wide (t:=333543424) (p:=111151015) (a:=4464) (b:=11072) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4463l4464)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4463l5464)
 (WideRows.Chain.leaf row293x4463l6464)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4463l7464)
 (WideRows.Chain.leaf row293x4463l8464))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4463l9464)
 (WideRows.Chain.leaf row293x4463l10464))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4464 : Span 17 293 4464 4483 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4483 : Span 17 293 4483 4484 :=
  Span.wide (t:=335038464) (p:=111649115) (a:=4484) (b:=11031) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4483l4484)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4483l5484)
 (WideRows.Chain.leaf row293x4483l6484)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4483l7484)
 (WideRows.Chain.leaf row293x4483l8484))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4483l9484)
 (WideRows.Chain.leaf row293x4483l10484))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4484 : Span 17 293 4484 4493 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4493 : Span 17 293 4493 4494 :=
  Span.wide (t:=335785984) (p:=111898165) (a:=4494) (b:=11011) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4493l4494)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4493l5494)
 (WideRows.Chain.leaf row293x4493l6494)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4493l7494)
 (WideRows.Chain.leaf row293x4493l8494))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4493l9494)
 (WideRows.Chain.leaf row293x4493l10494))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4494 : Span 17 293 4494 4507 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4507 : Span 17 293 4507 4508 :=
  Span.wide (t:=336832512) (p:=112246835) (a:=4508) (b:=10983) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4507l4508)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4507l5508)
 (WideRows.Chain.leaf row293x4507l6508)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4507l7508)
 (WideRows.Chain.leaf row293x4507l8508))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4507l9508)
 (WideRows.Chain.leaf row293x4507l10508))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4508 : Span 17 293 4508 4513 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4513 : Span 17 293 4513 4514 :=
  Span.wide (t:=337281024) (p:=112396265) (a:=4514) (b:=10971) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4513l4514)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4513l5514)
 (WideRows.Chain.leaf row293x4513l6514)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4513l7514)
 (WideRows.Chain.leaf row293x4513l8514))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4513l9514)
 (WideRows.Chain.leaf row293x4513l10514))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4514 : Span 17 293 4514 4517 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4517 : Span 17 293 4517 4518 :=
  Span.wide (t:=337580032) (p:=112495885) (a:=4518) (b:=10964) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4517l4518)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4517l5518)
 (WideRows.Chain.leaf row293x4517l6518)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4517l7518)
 (WideRows.Chain.leaf row293x4517l8518))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4517l9518)
 (WideRows.Chain.leaf row293x4517l10518))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4518 : Span 17 293 4518 4519 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4519 : Span 17 293 4519 4520 :=
  Span.wide (t:=337729536) (p:=112545695) (a:=4520) (b:=10960) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4519l4520)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4519l5520)
 (WideRows.Chain.leaf row293x4519l6520)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4519l7520)
 (WideRows.Chain.leaf row293x4519l8520))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4519l9520)
 (WideRows.Chain.leaf row293x4519l10520))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4520 : Span 17 293 4520 4547 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4547 : Span 17 293 4547 4548 :=
  Span.wide (t:=339822592) (p:=113243035) (a:=4548) (b:=10905) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4547l4548)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4547l5548)
 (WideRows.Chain.leaf row293x4547l6548)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4547l7548)
 (WideRows.Chain.leaf row293x4547l8548))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4547l9548)
 (WideRows.Chain.leaf row293x4547l10548))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4548 : Span 17 293 4548 4549 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4549 : Span 17 293 4549 4550 :=
  Span.wide (t:=339972096) (p:=113292845) (a:=4550) (b:=10902) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4549l4550)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4549l5550)
 (WideRows.Chain.leaf row293x4549l6550)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4549l7550)
 (WideRows.Chain.leaf row293x4549l8550))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4549l9550)
 (WideRows.Chain.leaf row293x4549l10550))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4550 : Span 17 293 4550 4567 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4567 : Span 17 293 4567 4568 :=
  Span.wide (t:=341317632) (p:=113741135) (a:=4568) (b:=10867) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4567l4568)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4567l5568)
 (WideRows.Chain.leaf row293x4567l6568)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4567l7568)
 (WideRows.Chain.leaf row293x4567l8568))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4567l9568)
 (WideRows.Chain.leaf row293x4567l10568))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4568 : Span 17 293 4568 4583 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4583 : Span 17 293 4583 4584 :=
  Span.wide (t:=342513664) (p:=114139615) (a:=4584) (b:=10837) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4583l4584)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4583l5584)
 (WideRows.Chain.leaf row293x4583l6584)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4583l7584)
 (WideRows.Chain.leaf row293x4583l8584))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4583l9584)
 (WideRows.Chain.leaf row293x4583l10584))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4584 : Span 17 293 4584 4597 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4597 : Span 17 293 4597 4598 :=
  Span.wide (t:=343560192) (p:=114488285) (a:=4598) (b:=10811) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4597l4598)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4597l5598)
 (WideRows.Chain.leaf row293x4597l6598)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4597l7598)
 (WideRows.Chain.leaf row293x4597l8598))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4597l9598)
 (WideRows.Chain.leaf row293x4597l10598))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4598 : Span 17 293 4598 4603 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4603 : Span 17 293 4603 4604 :=
  Span.wide (t:=344008704) (p:=114637715) (a:=4604) (b:=10800) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4603l4604)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4603l5604)
 (WideRows.Chain.leaf row293x4603l6604)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4603l7604)
 (WideRows.Chain.leaf row293x4603l8604))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4603l9604)
 (WideRows.Chain.leaf row293x4603l10604))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4604 : Span 17 293 4604 4637 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4637 : Span 17 293 4637 4638 :=
  Span.wide (t:=346550272) (p:=115484485) (a:=4638) (b:=10739) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4637l4638)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4637l5638)
 (WideRows.Chain.leaf row293x4637l6638)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4637l7638)
 (WideRows.Chain.leaf row293x4637l8638))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4637l9638)
 (WideRows.Chain.leaf row293x4637l10638))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4638 : Span 17 293 4638 4639 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4639 : Span 17 293 4639 4640 :=
  Span.wide (t:=346699776) (p:=115534295) (a:=4640) (b:=10735) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4639l4640)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4639l5640)
 (WideRows.Chain.leaf row293x4639l6640)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4639l7640)
 (WideRows.Chain.leaf row293x4639l8640))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4639l9640)
 (WideRows.Chain.leaf row293x4639l10640))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4640 : Span 17 293 4640 4643 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4643 : Span 17 293 4643 4644 :=
  Span.wide (t:=346998784) (p:=115633915) (a:=4644) (b:=10728) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4643l4644)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4643l5644)
 (WideRows.Chain.leaf row293x4643l6644)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4643l7644)
 (WideRows.Chain.leaf row293x4643l8644))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4643l9644)
 (WideRows.Chain.leaf row293x4643l10644))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4644 : Span 17 293 4644 4649 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4649 : Span 17 293 4649 4650 :=
  Span.wide (t:=347447296) (p:=115783345) (a:=4650) (b:=10717) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4649l4650)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4649l5650)
 (WideRows.Chain.leaf row293x4649l6650)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4649l7650)
 (WideRows.Chain.leaf row293x4649l8650))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4649l9650)
 (WideRows.Chain.leaf row293x4649l10650))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4650 : Span 17 293 4650 4657 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4657 : Span 17 293 4657 4658 :=
  Span.wide (t:=348045312) (p:=115982585) (a:=4658) (b:=10703) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4657l4658)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4657l5658)
 (WideRows.Chain.leaf row293x4657l6658)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4657l7658)
 (WideRows.Chain.leaf row293x4657l8658))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4657l9658)
 (WideRows.Chain.leaf row293x4657l10658))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4658 : Span 17 293 4658 4663 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4663 : Span 17 293 4663 4664 :=
  Span.wide (t:=348493824) (p:=116132015) (a:=4664) (b:=10693) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4663l4664)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4663l5664)
 (WideRows.Chain.leaf row293x4663l6664)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4663l7664)
 (WideRows.Chain.leaf row293x4663l8664))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4663l9664)
 (WideRows.Chain.leaf row293x4663l10664))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4664 : Span 17 293 4664 4673 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4673 : Span 17 293 4673 4674 :=
  Span.wide (t:=349241344) (p:=116381065) (a:=4674) (b:=10675) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4673l4674)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4673l5674)
 (WideRows.Chain.leaf row293x4673l6674)))
 (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4673l7674)
 (WideRows.Chain.leaf row293x4673l8674))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4673l9674)
 (WideRows.Chain.leaf row293x4673l10674))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4674 : Span 17 293 4674 4679 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4679 : Span 17 293 4679 4680 :=
  Span.wide (t:=349689856) (p:=116530495) (a:=4680) (b:=10665) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4679l4680)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4679l5680)
 (WideRows.Chain.leaf row293x4679l6680)))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4679l7680)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4679l8680)
 (WideRows.Chain.leaf row293x4679l9680))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4680 : Span 17 293 4680 4703 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4703 : Span 17 293 4703 4704 :=
  Span.wide (t:=351483904) (p:=117128215) (a:=4704) (b:=10624) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4703l4704)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4703l5704)
 (WideRows.Chain.leaf row293x4703l6704)))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4703l7704)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4703l8704)
 (WideRows.Chain.leaf row293x4703l9704))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4704 : Span 17 293 4704 4723 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4723 : Span 17 293 4723 4724 :=
  Span.wide (t:=352978944) (p:=117626315) (a:=4724) (b:=10590) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4723l4724)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4723l5724)
 (WideRows.Chain.leaf row293x4723l6724)))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4723l7724)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4723l8724)
 (WideRows.Chain.leaf row293x4723l9724))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4724 : Span 17 293 4724 4729 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4729 : Span 17 293 4729 4730 :=
  Span.wide (t:=353427456) (p:=117775745) (a:=4730) (b:=10580) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4729l4730)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4729l5730)
 (WideRows.Chain.leaf row293x4729l6730)))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4729l7730)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4729l8730)
 (WideRows.Chain.leaf row293x4729l9730))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4730 : Span 17 293 4730 4733 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4733 : Span 17 293 4733 4734 :=
  Span.wide (t:=353726464) (p:=117875365) (a:=4734) (b:=10573) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4733l4734)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4733l5734)
 (WideRows.Chain.leaf row293x4733l6734)))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4733l7734)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4733l8734)
 (WideRows.Chain.leaf row293x4733l9734))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4734 : Span 17 293 4734 4759 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4759 : Span 17 293 4759 4760 :=
  Span.wide (t:=355670016) (p:=118522895) (a:=4760) (b:=10530) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4759l4760)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4759l5760)
 (WideRows.Chain.leaf row293x4759l6760)))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4759l7760)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4759l8760)
 (WideRows.Chain.leaf row293x4759l9760))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4760 : Span 17 293 4760 4783 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4783 : Span 17 293 4783 4784 :=
  Span.wide (t:=357464064) (p:=119120615) (a:=4784) (b:=10492) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4783l4784)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4783l5784)
 (WideRows.Chain.leaf row293x4783l6784)))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4783l7784)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4783l8784)
 (WideRows.Chain.leaf row293x4783l9784))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4784 : Span 17 293 4784 4787 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4787 : Span 17 293 4787 4788 :=
  Span.wide (t:=357763072) (p:=119220235) (a:=4788) (b:=10485) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4787l4788)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4787l5788)
 (WideRows.Chain.leaf row293x4787l6788)))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4787l7788)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4787l8788)
 (WideRows.Chain.leaf row293x4787l9788))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4788 : Span 17 293 4788 4789 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4789 : Span 17 293 4789 4790 :=
  Span.wide (t:=357912576) (p:=119270045) (a:=4790) (b:=10482) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4789l4790)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4789l5790)
 (WideRows.Chain.leaf row293x4789l6790)))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4789l7790)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4789l8790)
 (WideRows.Chain.leaf row293x4789l9790))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4790 : Span 17 293 4790 4793 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4793 : Span 17 293 4793 4794 :=
  Span.wide (t:=358211584) (p:=119369665) (a:=4794) (b:=10476) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4793l4794)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4793l5794)
 (WideRows.Chain.leaf row293x4793l6794)))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4793l7794)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4793l8794)
 (WideRows.Chain.leaf row293x4793l9794))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4794 : Span 17 293 4794 4799 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4799 : Span 17 293 4799 4800 :=
  Span.wide (t:=358660096) (p:=119519095) (a:=4800) (b:=10466) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4799l4800)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4799l5800)
 (WideRows.Chain.leaf row293x4799l6800)))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4799l7800)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4799l8800)
 (WideRows.Chain.leaf row293x4799l9800))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4800 : Span 17 293 4800 4813 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4813 : Span 17 293 4813 4814 :=
  Span.wide (t:=359706624) (p:=119867765) (a:=4814) (b:=10444) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4813l4814)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4813l5814)
 (WideRows.Chain.leaf row293x4813l6814)))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4813l7814)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4813l8814)
 (WideRows.Chain.leaf row293x4813l9814))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4814 : Span 17 293 4814 4817 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4817 : Span 17 293 4817 4818 :=
  Span.wide (t:=360005632) (p:=119967385) (a:=4818) (b:=10438) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4817l4818)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4817l5818)
 (WideRows.Chain.leaf row293x4817l6818)))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4817l7818)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4817l8818)
 (WideRows.Chain.leaf row293x4817l9818))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4818 : Span 17 293 4818 4877 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4877 : Span 17 293 4877 4878 :=
  Span.wide (t:=364490752) (p:=121461685) (a:=4878) (b:=10346) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4877l4878)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4877l5878)
 (WideRows.Chain.leaf row293x4877l6878)))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4877l7878)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4877l8878)
 (WideRows.Chain.leaf row293x4877l9878))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4878 : Span 17 293 4878 4889 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4889 : Span 17 293 4889 4890 :=
  Span.wide (t:=365387776) (p:=121760545) (a:=4890) (b:=10328) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4889l4890)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4889l5890)
 (WideRows.Chain.leaf row293x4889l6890)))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4889l7890)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4889l8890)
 (WideRows.Chain.leaf row293x4889l9890))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4890 : Span 17 293 4890 4903 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4903 : Span 17 293 4903 4904 :=
  Span.wide (t:=366434304) (p:=122109215) (a:=4904) (b:=10307) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4903l4904)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4903l5904)
 (WideRows.Chain.leaf row293x4903l6904)))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4903l7904)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4903l8904)
 (WideRows.Chain.leaf row293x4903l9904))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4904 : Span 17 293 4904 4909 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4909 : Span 17 293 4909 4910 :=
  Span.wide (t:=366882816) (p:=122258645) (a:=4910) (b:=10298) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4909l4910)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4909l5910)
 (WideRows.Chain.leaf row293x4909l6910)))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4909l7910)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4909l8910)
 (WideRows.Chain.leaf row293x4909l9910))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4910 : Span 17 293 4910 4919 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4919 : Span 17 293 4919 4920 :=
  Span.wide (t:=367630336) (p:=122507695) (a:=4920) (b:=10284) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4919l4920)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4919l5920)
 (WideRows.Chain.leaf row293x4919l6920)))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4919l7920)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4919l8920)
 (WideRows.Chain.leaf row293x4919l9920))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4920 : Span 17 293 4920 4933 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4933 : Span 17 293 4933 4934 :=
  Span.wide (t:=368676864) (p:=122856365) (a:=4934) (b:=10263) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4933l4934)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4933l5934)
 (WideRows.Chain.leaf row293x4933l6934)))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4933l7934)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4933l8934)
 (WideRows.Chain.leaf row293x4933l9934))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4934 : Span 17 293 4934 4937 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4937 : Span 17 293 4937 4938 :=
  Span.wide (t:=368975872) (p:=122955985) (a:=4938) (b:=10258) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4937l4938)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4937l5938)
 (WideRows.Chain.leaf row293x4937l6938)))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4937l7938)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4937l8938)
 (WideRows.Chain.leaf row293x4937l9938))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4938 : Span 17 293 4938 4943 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4943 : Span 17 293 4943 4944 :=
  Span.wide (t:=369424384) (p:=123105415) (a:=4944) (b:=10249) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4943l4944)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4943l5944)
 (WideRows.Chain.leaf row293x4943l6944)))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4943l7944)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4943l8944)
 (WideRows.Chain.leaf row293x4943l9944))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4944 : Span 17 293 4944 4957 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4957 : Span 17 293 4957 4958 :=
  Span.wide (t:=370470912) (p:=123454085) (a:=4958) (b:=10229) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4957l4958)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4957l5958)
 (WideRows.Chain.leaf row293x4957l6958)))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4957l7958)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4957l8958)
 (WideRows.Chain.leaf row293x4957l9958))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4958 : Span 17 293 4958 4967 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4967 : Span 17 293 4967 4968 :=
  Span.wide (t:=371218432) (p:=123703135) (a:=4968) (b:=10215) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4967l4968)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4967l5968)
 (WideRows.Chain.leaf row293x4967l6968)))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4967l7968)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4967l8968)
 (WideRows.Chain.leaf row293x4967l9968))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4968 : Span 17 293 4968 4969 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4969 : Span 17 293 4969 4970 :=
  Span.wide (t:=371367936) (p:=123752945) (a:=4970) (b:=10212) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4969l4970)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4969l5970)
 (WideRows.Chain.leaf row293x4969l6970)))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4969l7970)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4969l8970)
 (WideRows.Chain.leaf row293x4969l9970))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4970 : Span 17 293 4970 4973 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4973 : Span 17 293 4973 4974 :=
  Span.wide (t:=371666944) (p:=123852565) (a:=4974) (b:=10207) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4973l4974)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4973l5974)
 (WideRows.Chain.leaf row293x4973l6974)))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4973l7974)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4973l8974)
 (WideRows.Chain.leaf row293x4973l9974))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4974 : Span 17 293 4974 4987 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4987 : Span 17 293 4987 4988 :=
  Span.wide (t:=372713472) (p:=124201235) (a:=4988) (b:=10187) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4987l4988)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4987l5988)
 (WideRows.Chain.leaf row293x4987l6988)))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4987l7988)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4987l8988)
 (WideRows.Chain.leaf row293x4987l9988))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4988 : Span 17 293 4988 4993 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4993 : Span 17 293 4993 4994 :=
  Span.wide (t:=373161984) (p:=124350665) (a:=4994) (b:=10179) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x4993l4994)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4993l5994)
 (WideRows.Chain.leaf row293x4993l6994)))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4993l7994)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x4993l8994)
 (WideRows.Chain.leaf row293x4993l9994))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece4994 : Span 17 293 4994 5003 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5003 : Span 17 293 5003 5004 :=
  Span.wide (t:=373909504) (p:=124599715) (a:=5004) (b:=10165) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5003l5004)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5003l6004)
 (WideRows.Chain.leaf row293x5003l7004)))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5003l8004)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5003l9004)
 (WideRows.Chain.leaf row293x5003l10004))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5004 : Span 17 293 5004 5009 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5009 : Span 17 293 5009 5010 :=
  Span.wide (t:=374358016) (p:=124749145) (a:=5010) (b:=10157) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5009l5010)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5009l6010)
 (WideRows.Chain.leaf row293x5009l7010)))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5009l8010)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5009l9010)
 (WideRows.Chain.leaf row293x5009l10010))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5010 : Span 17 293 5010 5023 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5023 : Span 17 293 5023 5024 :=
  Span.wide (t:=375404544) (p:=125097815) (a:=5024) (b:=10138) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5023l5024)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5023l6024)
 (WideRows.Chain.leaf row293x5023l7024)))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5023l8024)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5023l9024)
 (WideRows.Chain.leaf row293x5023l10024))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5024 : Span 17 293 5024 5039 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5039 : Span 17 293 5039 5040 :=
  Span.wide (t:=376600576) (p:=125496295) (a:=5040) (b:=10116) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5039l5040)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5039l6040)
 (WideRows.Chain.leaf row293x5039l7040)))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5039l8040)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5039l9040)
 (WideRows.Chain.leaf row293x5039l10040))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5040 : Span 17 293 5040 5059 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5059 : Span 17 293 5059 5060 :=
  Span.wide (t:=378095616) (p:=125994395) (a:=5060) (b:=10089) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5059l5060)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5059l6060)
 (WideRows.Chain.leaf row293x5059l7060)))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5059l8060)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5059l9060)
 (WideRows.Chain.leaf row293x5059l10060))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5060 : Span 17 293 5060 5077 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5077 : Span 17 293 5077 5078 :=
  Span.wide (t:=379441152) (p:=126442685) (a:=5078) (b:=10066) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5077l5078)
 (WideRows.Chain.leaf row293x5077l6078))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5077l7078)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5077l8078)
 (WideRows.Chain.leaf row293x5077l9078))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5078 : Span 17 293 5078 5087 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5087 : Span 17 293 5087 5088 :=
  Span.wide (t:=380188672) (p:=126691735) (a:=5088) (b:=10052) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5087l5088)
 (WideRows.Chain.leaf row293x5087l6088))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5087l7088)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5087l8088)
 (WideRows.Chain.leaf row293x5087l9088))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5088 : Span 17 293 5088 5099 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5099 : Span 17 293 5099 5100 :=
  Span.wide (t:=381085696) (p:=126990595) (a:=5100) (b:=10037) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5099l5100)
 (WideRows.Chain.leaf row293x5099l6100))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5099l7100)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5099l8100)
 (WideRows.Chain.leaf row293x5099l9100))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5100 : Span 17 293 5100 5107 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5107 : Span 17 293 5107 5108 :=
  Span.wide (t:=381683712) (p:=127189835) (a:=5108) (b:=10027) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5107l5108)
 (WideRows.Chain.leaf row293x5107l6108))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5107l7108)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5107l8108)
 (WideRows.Chain.leaf row293x5107l9108))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5108 : Span 17 293 5108 5113 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5113 : Span 17 293 5113 5114 :=
  Span.wide (t:=382132224) (p:=127339265) (a:=5114) (b:=10019) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5113l5114)
 (WideRows.Chain.leaf row293x5113l6114))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5113l7114)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5113l8114)
 (WideRows.Chain.leaf row293x5113l9114))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5114 : Span 17 293 5114 5119 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5119 : Span 17 293 5119 5120 :=
  Span.wide (t:=382580736) (p:=127488695) (a:=5120) (b:=10011) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5119l5120)
 (WideRows.Chain.leaf row293x5119l6120))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5119l7120)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5119l8120)
 (WideRows.Chain.leaf row293x5119l9120))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5120 : Span 17 293 5120 5147 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5147 : Span 17 293 5147 5148 :=
  Span.wide (t:=384673792) (p:=128186035) (a:=5148) (b:=9976) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5147l5148)
 (WideRows.Chain.leaf row293x5147l6148))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5147l7148)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5147l8148)
 (WideRows.Chain.leaf row293x5147l9148))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5148 : Span 17 293 5148 5153 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5153 : Span 17 293 5153 5154 :=
  Span.wide (t:=385122304) (p:=128335465) (a:=5154) (b:=9968) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5153l5154)
 (WideRows.Chain.leaf row293x5153l6154))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5153l7154)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5153l8154)
 (WideRows.Chain.leaf row293x5153l9154))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5154 : Span 17 293 5154 5167 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5167 : Span 17 293 5167 5168 :=
  Span.wide (t:=386168832) (p:=128684135) (a:=5168) (b:=9951) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5167l5168)
 (WideRows.Chain.leaf row293x5167l6168))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5167l7168)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5167l8168)
 (WideRows.Chain.leaf row293x5167l9168))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5168 : Span 17 293 5168 5179 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5179 : Span 17 293 5179 5180 :=
  Span.wide (t:=387065856) (p:=128982995) (a:=5180) (b:=9936) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5179l5180)
 (WideRows.Chain.leaf row293x5179l6180))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5179l7180)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5179l8180)
 (WideRows.Chain.leaf row293x5179l9180))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5180 : Span 17 293 5180 5189 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5189 : Span 17 293 5189 5190 :=
  Span.wide (t:=387813376) (p:=129232045) (a:=5190) (b:=9924) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5189l5190)
 (WideRows.Chain.leaf row293x5189l6190))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5189l7190)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5189l8190)
 (WideRows.Chain.leaf row293x5189l9190))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5190 : Span 17 293 5190 5197 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5197 : Span 17 293 5197 5198 :=
  Span.wide (t:=388411392) (p:=129431285) (a:=5198) (b:=9914) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5197l5198)
 (WideRows.Chain.leaf row293x5197l6198))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5197l7198)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5197l8198)
 (WideRows.Chain.leaf row293x5197l9198))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5198 : Span 17 293 5198 5209 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5209 : Span 17 293 5209 5210 :=
  Span.wide (t:=389308416) (p:=129730145) (a:=5210) (b:=9900) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5209l5210)
 (WideRows.Chain.leaf row293x5209l6210))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5209l7210)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5209l8210)
 (WideRows.Chain.leaf row293x5209l9210))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5210 : Span 17 293 5210 5227 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5227 : Span 17 293 5227 5228 :=
  Span.wide (t:=390653952) (p:=130178435) (a:=5228) (b:=9878) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5227l5228)
 (WideRows.Chain.leaf row293x5227l6228))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5227l7228)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5227l8228)
 (WideRows.Chain.leaf row293x5227l9228))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5228 : Span 17 293 5228 5233 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5233 : Span 17 293 5233 5234 :=
  Span.wide (t:=391102464) (p:=130327865) (a:=5234) (b:=9871) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5233l5234)
 (WideRows.Chain.leaf row293x5233l6234))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5233l7234)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5233l8234)
 (WideRows.Chain.leaf row293x5233l9234))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5234 : Span 17 293 5234 5273 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5273 : Span 17 293 5273 5274 :=
  Span.wide (t:=394092544) (p:=131324065) (a:=5274) (b:=9824) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5273l5274)
 (WideRows.Chain.leaf row293x5273l6274))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5273l7274)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5273l8274)
 (WideRows.Chain.leaf row293x5273l9274))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5274 : Span 17 293 5274 5279 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5279 : Span 17 293 5279 5280 :=
  Span.wide (t:=394541056) (p:=131473495) (a:=5280) (b:=9817) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5279l5280)
 (WideRows.Chain.leaf row293x5279l6280))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5279l7280)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5279l8280)
 (WideRows.Chain.leaf row293x5279l9280))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5280 : Span 17 293 5280 5297 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5297 : Span 17 293 5297 5298 :=
  Span.wide (t:=395886592) (p:=131921785) (a:=5298) (b:=9797) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5297l5298)
 (WideRows.Chain.leaf row293x5297l6298))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5297l7298)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5297l8298)
 (WideRows.Chain.leaf row293x5297l9298))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5298 : Span 17 293 5298 5303 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5303 : Span 17 293 5303 5304 :=
  Span.wide (t:=396335104) (p:=132071215) (a:=5304) (b:=9790) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5303l5304)
 (WideRows.Chain.leaf row293x5303l6304))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5303l7304)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5303l8304)
 (WideRows.Chain.leaf row293x5303l9304))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5304 : Span 17 293 5304 5309 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5309 : Span 17 293 5309 5310 :=
  Span.wide (t:=396783616) (p:=132220645) (a:=5310) (b:=9783) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5309l5310)
 (WideRows.Chain.leaf row293x5309l6310))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5309l7310)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5309l8310)
 (WideRows.Chain.leaf row293x5309l9310))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5310 : Span 17 293 5310 5323 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5323 : Span 17 293 5323 5324 :=
  Span.wide (t:=397830144) (p:=132569315) (a:=5324) (b:=9767) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5323l5324)
 (WideRows.Chain.leaf row293x5323l6324))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5323l7324)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5323l8324)
 (WideRows.Chain.leaf row293x5323l9324))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5324 : Span 17 293 5324 5333 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5333 : Span 17 293 5333 5334 :=
  Span.wide (t:=398577664) (p:=132818365) (a:=5334) (b:=9756) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5333l5334)
 (WideRows.Chain.leaf row293x5333l6334))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5333l7334)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5333l8334)
 (WideRows.Chain.leaf row293x5333l9334))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5334 : Span 17 293 5334 5347 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5347 : Span 17 293 5347 5348 :=
  Span.wide (t:=399624192) (p:=133167035) (a:=5348) (b:=9741) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5347l5348)
 (WideRows.Chain.leaf row293x5347l6348))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5347l7348)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5347l8348)
 (WideRows.Chain.leaf row293x5347l9348))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5348 : Span 17 293 5348 5387 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5387 : Span 17 293 5387 5388 :=
  Span.wide (t:=402614272) (p:=134163235) (a:=5388) (b:=9697) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5387l5388)
 (WideRows.Chain.leaf row293x5387l6388))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5387l7388)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5387l8388)
 (WideRows.Chain.leaf row293x5387l9388))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5388 : Span 17 293 5388 5393 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5393 : Span 17 293 5393 5394 :=
  Span.wide (t:=403062784) (p:=134312665) (a:=5394) (b:=9690) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5393l5394)
 (WideRows.Chain.leaf row293x5393l6394))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5393l7394)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5393l8394)
 (WideRows.Chain.leaf row293x5393l9394))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5394 : Span 17 293 5394 5399 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5399 : Span 17 293 5399 5400 :=
  Span.wide (t:=403511296) (p:=134462095) (a:=5400) (b:=9684) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5399l5400)
 (WideRows.Chain.leaf row293x5399l6400))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5399l7400)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5399l8400)
 (WideRows.Chain.leaf row293x5399l9400))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5400 : Span 17 293 5400 5413 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5413 : Span 17 293 5413 5414 :=
  Span.wide (t:=404557824) (p:=134810765) (a:=5414) (b:=9669) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5413l5414)
 (WideRows.Chain.leaf row293x5413l6414))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5413l7414)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5413l8414)
 (WideRows.Chain.leaf row293x5413l9414))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5414 : Span 17 293 5414 5417 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5417 : Span 17 293 5417 5418 :=
  Span.wide (t:=404856832) (p:=134910385) (a:=5418) (b:=9665) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5417l5418)
 (WideRows.Chain.leaf row293x5417l6418))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5417l7418)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5417l8418)
 (WideRows.Chain.leaf row293x5417l9418))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5418 : Span 17 293 5418 5419 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5419 : Span 17 293 5419 5420 :=
  Span.wide (t:=405006336) (p:=134960195) (a:=5420) (b:=9663) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5419l5420)
 (WideRows.Chain.leaf row293x5419l6420))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5419l7420)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5419l8420)
 (WideRows.Chain.leaf row293x5419l9420))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5420 : Span 17 293 5420 5437 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5437 : Span 17 293 5437 5438 :=
  Span.wide (t:=406351872) (p:=135408485) (a:=5438) (b:=9644) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5437l5438)
 (WideRows.Chain.leaf row293x5437l6438))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5437l7438)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5437l8438)
 (WideRows.Chain.leaf row293x5437l9438))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5438 : Span 17 293 5438 5443 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5443 : Span 17 293 5443 5444 :=
  Span.wide (t:=406800384) (p:=135557915) (a:=5444) (b:=9637) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5443l5444)
 (WideRows.Chain.leaf row293x5443l6444))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5443l7444)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5443l8444)
 (WideRows.Chain.leaf row293x5443l9444))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5444 : Span 17 293 5444 5449 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5449 : Span 17 293 5449 5450 :=
  Span.wide (t:=407248896) (p:=135707345) (a:=5450) (b:=9631) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5449l5450)
 (WideRows.Chain.leaf row293x5449l6450))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5449l7450)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5449l8450)
 (WideRows.Chain.leaf row293x5449l9450))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5450 : Span 17 293 5450 5477 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5477 : Span 17 293 5477 5478 :=
  Span.wide (t:=409341952) (p:=136404685) (a:=5478) (b:=9602) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5477l5478)
 (WideRows.Chain.leaf row293x5477l6478))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5477l7478)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5477l8478)
 (WideRows.Chain.leaf row293x5477l9478))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5478 : Span 17 293 5478 5479 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5479 : Span 17 293 5479 5480 :=
  Span.wide (t:=409491456) (p:=136454495) (a:=5480) (b:=9600) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5479l5480)
 (WideRows.Chain.leaf row293x5479l6480))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5479l7480)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5479l8480)
 (WideRows.Chain.leaf row293x5479l9480))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5480 : Span 17 293 5480 5483 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5483 : Span 17 293 5483 5484 :=
  Span.wide (t:=409790464) (p:=136554115) (a:=5484) (b:=9596) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5483l5484)
 (WideRows.Chain.leaf row293x5483l6484))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5483l7484)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5483l8484)
 (WideRows.Chain.leaf row293x5483l9484))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5484 : Span 17 293 5484 5503 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5503 : Span 17 293 5503 5504 :=
  Span.wide (t:=411285504) (p:=137052215) (a:=5504) (b:=9576) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5503l5504)
 (WideRows.Chain.leaf row293x5503l6504))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5503l7504)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5503l8504)
 (WideRows.Chain.leaf row293x5503l9504))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5504 : Span 17 293 5504 5507 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5507 : Span 17 293 5507 5508 :=
  Span.wide (t:=411584512) (p:=137151835) (a:=5508) (b:=9572) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5507l5508)
 (WideRows.Chain.leaf row293x5507l6508))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5507l7508)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5507l8508)
 (WideRows.Chain.leaf row293x5507l9508))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5508 : Span 17 293 5508 5519 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5519 : Span 17 293 5519 5520 :=
  Span.wide (t:=412481536) (p:=137450695) (a:=5520) (b:=9560) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5519l5520)
 (WideRows.Chain.leaf row293x5519l6520))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5519l7520)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5519l8520)
 (WideRows.Chain.leaf row293x5519l9520))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5520 : Span 17 293 5520 5527 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5527 : Span 17 293 5527 5528 :=
  Span.wide (t:=413079552) (p:=137649935) (a:=5528) (b:=9552) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5527l5528)
 (WideRows.Chain.leaf row293x5527l6528))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5527l7528)
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5527l8528)
 (WideRows.Chain.leaf row293x5527l9528))))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5528 : Span 17 293 5528 5557 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5557 : Span 17 293 5557 5558 :=
  Span.wide (t:=415322112) (p:=138397085) (a:=5558) (b:=9522) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5557l5558)
 (WideRows.Chain.leaf row293x5557l6558))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5557l7558)
 (WideRows.Chain.leaf row293x5557l8558)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5558 : Span 17 293 5558 5563 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5563 : Span 17 293 5563 5564 :=
  Span.wide (t:=415770624) (p:=138546515) (a:=5564) (b:=9516) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5563l5564)
 (WideRows.Chain.leaf row293x5563l6564))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5563l7564)
 (WideRows.Chain.leaf row293x5563l8564)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5564 : Span 17 293 5564 5569 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5569 : Span 17 293 5569 5570 :=
  Span.wide (t:=416219136) (p:=138695945) (a:=5570) (b:=9510) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5569l5570)
 (WideRows.Chain.leaf row293x5569l6570))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5569l7570)
 (WideRows.Chain.leaf row293x5569l8570)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5570 : Span 17 293 5570 5573 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5573 : Span 17 293 5573 5574 :=
  Span.wide (t:=416518144) (p:=138795565) (a:=5574) (b:=9507) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5573l5574)
 (WideRows.Chain.leaf row293x5573l6574))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5573l7574)
 (WideRows.Chain.leaf row293x5573l8574)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5574 : Span 17 293 5574 5623 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5623 : Span 17 293 5623 5624 :=
  Span.wide (t:=420255744) (p:=140040815) (a:=5624) (b:=9459) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5623l5624)
 (WideRows.Chain.leaf row293x5623l6624))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5623l7624)
 (WideRows.Chain.leaf row293x5623l8624)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5624 : Span 17 293 5624 5639 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5639 : Span 17 293 5639 5640 :=
  Span.wide (t:=421451776) (p:=140439295) (a:=5640) (b:=9444) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5639l5640)
 (WideRows.Chain.leaf row293x5639l6640))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5639l7640)
 (WideRows.Chain.leaf row293x5639l8640)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5640 : Span 17 293 5640 5647 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5647 : Span 17 293 5647 5648 :=
  Span.wide (t:=422049792) (p:=140638535) (a:=5648) (b:=9436) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5647l5648)
 (WideRows.Chain.leaf row293x5647l6648))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5647l7648)
 (WideRows.Chain.leaf row293x5647l8648)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5648 : Span 17 293 5648 5653 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5653 : Span 17 293 5653 5654 :=
  Span.wide (t:=422498304) (p:=140787965) (a:=5654) (b:=9431) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5653l5654)
 (WideRows.Chain.leaf row293x5653l6654))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5653l7654)
 (WideRows.Chain.leaf row293x5653l8654)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5654 : Span 17 293 5654 5657 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5657 : Span 17 293 5657 5658 :=
  Span.wide (t:=422797312) (p:=140887585) (a:=5658) (b:=9427) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5657l5658)
 (WideRows.Chain.leaf row293x5657l6658))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5657l7658)
 (WideRows.Chain.leaf row293x5657l8658)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5658 : Span 17 293 5658 5659 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5659 : Span 17 293 5659 5660 :=
  Span.wide (t:=422946816) (p:=140937395) (a:=5660) (b:=9425) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5659l5660)
 (WideRows.Chain.leaf row293x5659l6660))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5659l7660)
 (WideRows.Chain.leaf row293x5659l8660)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5660 : Span 17 293 5660 5669 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5669 : Span 17 293 5669 5670 :=
  Span.wide (t:=423694336) (p:=141186445) (a:=5670) (b:=9416) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5669l5670)
 (WideRows.Chain.leaf row293x5669l6670))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5669l7670)
 (WideRows.Chain.leaf row293x5669l8670)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5670 : Span 17 293 5670 5683 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5683 : Span 17 293 5683 5684 :=
  Span.wide (t:=424740864) (p:=141535115) (a:=5684) (b:=9403) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5683l5684)
 (WideRows.Chain.leaf row293x5683l6684))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5683l7684)
 (WideRows.Chain.leaf row293x5683l8684)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5684 : Span 17 293 5684 5689 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5689 : Span 17 293 5689 5690 :=
  Span.wide (t:=425189376) (p:=141684545) (a:=5690) (b:=9398) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5689l5690)
 (WideRows.Chain.leaf row293x5689l6690))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5689l7690)
 (WideRows.Chain.leaf row293x5689l8690)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5690 : Span 17 293 5690 5693 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5693 : Span 17 293 5693 5694 :=
  Span.wide (t:=425488384) (p:=141784165) (a:=5694) (b:=9394) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5693l5694)
 (WideRows.Chain.leaf row293x5693l6694))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5693l7694)
 (WideRows.Chain.leaf row293x5693l8694)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5694 : Span 17 293 5694 5717 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5717 : Span 17 293 5717 5718 :=
  Span.wide (t:=427282432) (p:=142381885) (a:=5718) (b:=9372) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5717l5718)
 (WideRows.Chain.leaf row293x5717l6718))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5717l7718)
 (WideRows.Chain.leaf row293x5717l8718)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5718 : Span 17 293 5718 5737 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5737 : Span 17 293 5737 5738 :=
  Span.wide (t:=428777472) (p:=142879985) (a:=5738) (b:=9354) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5737l5738)
 (WideRows.Chain.leaf row293x5737l6738))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5737l7738)
 (WideRows.Chain.leaf row293x5737l8738)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5738 : Span 17 293 5738 5743 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5743 : Span 17 293 5743 5744 :=
  Span.wide (t:=429225984) (p:=143029415) (a:=5744) (b:=9349) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5743l5744)
 (WideRows.Chain.leaf row293x5743l6744))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5743l7744)
 (WideRows.Chain.leaf row293x5743l8744)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5744 : Span 17 293 5744 5749 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5749 : Span 17 293 5749 5750 :=
  Span.wide (t:=429674496) (p:=143178845) (a:=5750) (b:=9344) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5749l5750)
 (WideRows.Chain.leaf row293x5749l6750))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5749l7750)
 (WideRows.Chain.leaf row293x5749l8750)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5750 : Span 17 293 5750 5779 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5779 : Span 17 293 5779 5780 :=
  Span.wide (t:=431917056) (p:=143925995) (a:=5780) (b:=9318) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5779l5780)
 (WideRows.Chain.leaf row293x5779l6780))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5779l7780)
 (WideRows.Chain.leaf row293x5779l8780)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5780 : Span 17 293 5780 5783 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5783 : Span 17 293 5783 5784 :=
  Span.wide (t:=432216064) (p:=144025615) (a:=5784) (b:=9314) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5783l5784)
 (WideRows.Chain.leaf row293x5783l6784))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5783l7784)
 (WideRows.Chain.leaf row293x5783l8784)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5784 : Span 17 293 5784 5807 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5807 : Span 17 293 5807 5808 :=
  Span.wide (t:=434010112) (p:=144623335) (a:=5808) (b:=9294) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5807l5808)
 (WideRows.Chain.leaf row293x5807l6808))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5807l7808)
 (WideRows.Chain.leaf row293x5807l8808)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5808 : Span 17 293 5808 5813 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5813 : Span 17 293 5813 5814 :=
  Span.wide (t:=434458624) (p:=144772765) (a:=5814) (b:=9289) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5813l5814)
 (WideRows.Chain.leaf row293x5813l6814))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5813l7814)
 (WideRows.Chain.leaf row293x5813l8814)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5814 : Span 17 293 5814 5827 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5827 : Span 17 293 5827 5828 :=
  Span.wide (t:=435505152) (p:=145121435) (a:=5828) (b:=9277) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5827l5828)
 (WideRows.Chain.leaf row293x5827l6828))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5827l7828)
 (WideRows.Chain.leaf row293x5827l8828)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5828 : Span 17 293 5828 5839 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5839 : Span 17 293 5839 5840 :=
  Span.wide (t:=436402176) (p:=145420295) (a:=5840) (b:=9267) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5839l5840)
 (WideRows.Chain.leaf row293x5839l6840))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5839l7840)
 (WideRows.Chain.leaf row293x5839l8840)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5840 : Span 17 293 5840 5843 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5843 : Span 17 293 5843 5844 :=
  Span.wide (t:=436701184) (p:=145519915) (a:=5844) (b:=9263) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5843l5844)
 (WideRows.Chain.leaf row293x5843l6844))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5843l7844)
 (WideRows.Chain.leaf row293x5843l8844)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5844 : Span 17 293 5844 5857 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5857 : Span 17 293 5857 5858 :=
  Span.wide (t:=437747712) (p:=145868585) (a:=5858) (b:=9251) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5857l5858)
 (WideRows.Chain.leaf row293x5857l6858))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5857l7858)
 (WideRows.Chain.leaf row293x5857l8858)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5858 : Span 17 293 5858 5867 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5867 : Span 17 293 5867 5868 :=
  Span.wide (t:=438495232) (p:=146117635) (a:=5868) (b:=9243) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5867l5868)
 (WideRows.Chain.leaf row293x5867l6868))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5867l7868)
 (WideRows.Chain.leaf row293x5867l8868)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5868 : Span 17 293 5868 5869 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5869 : Span 17 293 5869 5870 :=
  Span.wide (t:=438644736) (p:=146167445) (a:=5870) (b:=9242) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5869l5870)
 (WideRows.Chain.leaf row293x5869l6870))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5869l7870)
 (WideRows.Chain.leaf row293x5869l8870)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5870 : Span 17 293 5870 5879 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5879 : Span 17 293 5879 5880 :=
  Span.wide (t:=439392256) (p:=146416495) (a:=5880) (b:=9233) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5879l5880)
 (WideRows.Chain.leaf row293x5879l6880))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5879l7880)
 (WideRows.Chain.leaf row293x5879l8880)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5880 : Span 17 293 5880 5897 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5897 : Span 17 293 5897 5898 :=
  Span.wide (t:=440737792) (p:=146864785) (a:=5898) (b:=9219) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5897l5898)
 (WideRows.Chain.leaf row293x5897l6898))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5897l7898)
 (WideRows.Chain.leaf row293x5897l8898)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5898 : Span 17 293 5898 5903 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5903 : Span 17 293 5903 5904 :=
  Span.wide (t:=441186304) (p:=147014215) (a:=5904) (b:=9214) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5903l5904)
 (WideRows.Chain.leaf row293x5903l6904))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5903l7904)
 (WideRows.Chain.leaf row293x5903l8904)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5904 : Span 17 293 5904 5923 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5923 : Span 17 293 5923 5924 :=
  Span.wide (t:=442681344) (p:=147512315) (a:=5924) (b:=9198) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5923l5924)
 (WideRows.Chain.leaf row293x5923l6924))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5923l7924)
 (WideRows.Chain.leaf row293x5923l8924)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5924 : Span 17 293 5924 5927 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5927 : Span 17 293 5927 5928 :=
  Span.wide (t:=442980352) (p:=147611935) (a:=5928) (b:=9194) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5927l5928)
 (WideRows.Chain.leaf row293x5927l6928))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5927l7928)
 (WideRows.Chain.leaf row293x5927l8928)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5928 : Span 17 293 5928 5939 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5939 : Span 17 293 5939 5940 :=
  Span.wide (t:=443877376) (p:=147910795) (a:=5940) (b:=9185) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5939l5940)
 (WideRows.Chain.leaf row293x5939l6940))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5939l7940)
 (WideRows.Chain.leaf row293x5939l8940)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5940 : Span 17 293 5940 5953 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5953 : Span 17 293 5953 5954 :=
  Span.wide (t:=444923904) (p:=148259465) (a:=5954) (b:=9174) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5953l5954)
 (WideRows.Chain.leaf row293x5953l6954))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5953l7954)
 (WideRows.Chain.leaf row293x5953l8954)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5954 : Span 17 293 5954 5987 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5987 : Span 17 293 5987 5988 :=
  Span.wide (t:=447465472) (p:=149106235) (a:=5988) (b:=9147) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x5987l5988)
 (WideRows.Chain.leaf row293x5987l6988))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x5987l7988)
 (WideRows.Chain.leaf row293x5987l8988)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece5988 : Span 17 293 5988 6007 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6007 : Span 17 293 6007 6008 :=
  Span.wide (t:=448960512) (p:=149604335) (a:=6008) (b:=9131) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x6007l6008)
 (WideRows.Chain.leaf row293x6007l7008))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x6007l8008)
 (WideRows.Chain.leaf row293x6007l9008)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6008 : Span 17 293 6008 6029 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6029 : Span 17 293 6029 6030 :=
  Span.wide (t:=450605056) (p:=150152245) (a:=6030) (b:=9115) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x6029l6030)
 (WideRows.Chain.leaf row293x6029l7030))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x6029l8030)
 (WideRows.Chain.leaf row293x6029l9030)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6030 : Span 17 293 6030 6037 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6037 : Span 17 293 6037 6038 :=
  Span.wide (t:=451203072) (p:=150351485) (a:=6038) (b:=9109) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x6037l6038)
 (WideRows.Chain.leaf row293x6037l7038))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x6037l8038)
 (WideRows.Chain.leaf row293x6037l9038)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6038 : Span 17 293 6038 6043 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6043 : Span 17 293 6043 6044 :=
  Span.wide (t:=451651584) (p:=150500915) (a:=6044) (b:=9104) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x6043l6044)
 (WideRows.Chain.leaf row293x6043l7044))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x6043l8044)
 (WideRows.Chain.leaf row293x6043l9044)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6044 : Span 17 293 6044 6047 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6047 : Span 17 293 6047 6048 :=
  Span.wide (t:=451950592) (p:=150600535) (a:=6048) (b:=9101) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row293x6047l6048)
 (WideRows.Chain.leaf row293x6047l7048))
 (WideRows.Chain.join (WideRows.Chain.leaf row293x6047l8048)
 (WideRows.Chain.leaf row293x6047l9048)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece6048 : Span 17 293 6048 6061 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)

end Conjectures.OddPerfect.ZelinskyZ12Tail293Part2834Part6061
