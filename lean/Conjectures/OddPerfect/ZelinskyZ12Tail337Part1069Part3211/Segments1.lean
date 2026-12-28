import Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.Arithmetic
import Conjectures.OddPerfect.ZelinskyZ12Tail337Part1069Part3211.Leaf72
import Conjectures.OddPerfect.ZelinskyZ12Tail337Part1069Part3211.Leaf73
import Conjectures.OddPerfect.ZelinskyZ12Tail337Part1069Part3211.Leaf74
import Conjectures.OddPerfect.ZelinskyZ12Tail337Part1069Part3211.Leaf75
import Conjectures.OddPerfect.ZelinskyZ12Tail337Part1069Part3211.Leaf76
import Conjectures.OddPerfect.ZelinskyZ12Tail337Part1069Part3211.Leaf77
import Conjectures.OddPerfect.ZelinskyZ12Tail337Part1069Part3211.Leaf78
import Conjectures.OddPerfect.ZelinskyZ12Tail337Part1069Part3211.Leaf79
import Conjectures.OddPerfect.ZelinskyZ12Tail337Part1069Part3211.Leaf80
import Conjectures.OddPerfect.ZelinskyZ12Tail337Part1069Part3211.Leaf81
import Conjectures.OddPerfect.ZelinskyZ12Tail337Part1069Part3211.Leaf82
import Conjectures.OddPerfect.ZelinskyZ12Tail337Part1069Part3211.Leaf83
import Conjectures.OddPerfect.ZelinskyZ12Tail337Part1069Part3211.Leaf84

namespace Conjectures.OddPerfect.ZelinskyZ12Tail337Part1069Part3211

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
theorem piece2240 : Span 17 337 2240 2243 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2243 : Span 17 337 2243 2244 :=
  Span.wide (t:=192847872) (p:=64250735) (a:=2244) (b:=6048) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row337x2243l2244)
 (WideRows.Chain.leaf row337x2243l3244))
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2243l4244)
 (WideRows.Chain.leaf row337x2243l5244)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2244 : Span 17 337 2244 2267 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2267 : Span 17 337 2267 2268 :=
  Span.wide (t:=194912256) (p:=64938215) (a:=2268) (b:=5991) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row337x2267l2268)
 (WideRows.Chain.leaf row337x2267l3268))
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2267l4268)
 (WideRows.Chain.leaf row337x2267l5268)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2268 : Span 17 337 2268 2269 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2269 : Span 17 337 2269 2270 :=
  Span.wide (t:=195084288) (p:=64995505) (a:=2270) (b:=5986) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row337x2269l2270)
 (WideRows.Chain.leaf row337x2269l3270))
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2269l4270)
 (WideRows.Chain.leaf row337x2269l5270)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2270 : Span 17 337 2270 2273 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2273 : Span 17 337 2273 2274 :=
  Span.wide (t:=195428352) (p:=65110085) (a:=2274) (b:=5977) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row337x2273l2274)
 (WideRows.Chain.leaf row337x2273l3274))
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2273l4274)
 (WideRows.Chain.leaf row337x2273l5274)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2274 : Span 17 337 2274 2287 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2287 : Span 17 337 2287 2288 :=
  Span.wide (t:=196632576) (p:=65511115) (a:=2288) (b:=5945) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row337x2287l2288)
 (WideRows.Chain.leaf row337x2287l3288))
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2287l4288)
 (WideRows.Chain.leaf row337x2287l5288)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2288 : Span 17 337 2288 2293 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2293 : Span 17 337 2293 2294 :=
  Span.wide (t:=197148672) (p:=65682985) (a:=2294) (b:=5932) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row337x2293l2294)
 (WideRows.Chain.leaf row337x2293l3294))
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2293l4294)
 (WideRows.Chain.leaf row337x2293l5294)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2294 : Span 17 337 2294 2297 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2297 : Span 17 337 2297 2298 :=
  Span.wide (t:=197492736) (p:=65797565) (a:=2298) (b:=5923) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row337x2297l2298)
 (WideRows.Chain.leaf row337x2297l3298))
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2297l4298)
 (WideRows.Chain.leaf row337x2297l5298)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2298 : Span 17 337 2298 2309 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2309 : Span 17 337 2309 2310 :=
  Span.wide (t:=198524928) (p:=66141305) (a:=2310) (b:=5897) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row337x2309l2310)
 (WideRows.Chain.leaf row337x2309l3310))
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2309l4310)
 (WideRows.Chain.leaf row337x2309l5310)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2310 : Span 17 337 2310 2333 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2333 : Span 17 337 2333 2334 :=
  Span.wide (t:=200589312) (p:=66828785) (a:=2334) (b:=5845) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row337x2333l2334)
 (WideRows.Chain.leaf row337x2333l3334))
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2333l4334)
 (WideRows.Chain.leaf row337x2333l5334)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2334 : Span 17 337 2334 2339 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2339 : Span 17 337 2339 2340 :=
  Span.wide (t:=201105408) (p:=67000655) (a:=2340) (b:=5833) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row337x2339l2340)
 (WideRows.Chain.leaf row337x2339l3340))
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2339l4340)
 (WideRows.Chain.leaf row337x2339l5340)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2340 : Span 17 337 2340 2357 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2357 : Span 17 337 2357 2358 :=
  Span.wide (t:=202653696) (p:=67516265) (a:=2358) (b:=5796) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row337x2357l2358)
 (WideRows.Chain.leaf row337x2357l3358))
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2357l4358)
 (WideRows.Chain.leaf row337x2357l5358)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2358 : Span 17 337 2358 2377 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2377 : Span 17 337 2377 2378 :=
  Span.wide (t:=204374016) (p:=68089165) (a:=2378) (b:=5756) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row337x2377l2378)
 (WideRows.Chain.leaf row337x2377l3378))
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2377l4378)
 (WideRows.Chain.leaf row337x2377l5378)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2378 : Span 17 337 2378 2383 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2383 : Span 17 337 2383 2384 :=
  Span.wide (t:=204890112) (p:=68261035) (a:=2384) (b:=5745) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row337x2383l2384)
 (WideRows.Chain.leaf row337x2383l3384))
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2383l4384)
 (WideRows.Chain.leaf row337x2383l5384)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2384 : Span 17 337 2384 2389 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2389 : Span 17 337 2389 2390 :=
  Span.wide (t:=205406208) (p:=68432905) (a:=2390) (b:=5733) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row337x2389l2390)
 (WideRows.Chain.leaf row337x2389l3390))
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2389l4390)
 (WideRows.Chain.leaf row337x2389l5390)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2390 : Span 17 337 2390 2393 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2393 : Span 17 337 2393 2394 :=
  Span.wide (t:=205750272) (p:=68547485) (a:=2394) (b:=5725) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row337x2393l2394)
 (WideRows.Chain.leaf row337x2393l3394))
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2393l4394)
 (WideRows.Chain.leaf row337x2393l5394)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2394 : Span 17 337 2394 2399 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2399 : Span 17 337 2399 2400 :=
  Span.wide (t:=206266368) (p:=68719355) (a:=2400) (b:=5714) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row337x2399l2400)
 (WideRows.Chain.leaf row337x2399l3400))
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2399l4400)
 (WideRows.Chain.leaf row337x2399l5400)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2400 : Span 17 337 2400 2417 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2417 : Span 17 337 2417 2418 :=
  Span.wide (t:=207814656) (p:=69234965) (a:=2418) (b:=5681) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row337x2417l2418)
 (WideRows.Chain.leaf row337x2417l3418))
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2417l4418)
 (WideRows.Chain.leaf row337x2417l5418)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2418 : Span 17 337 2418 2423 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2423 : Span 17 337 2423 2424 :=
  Span.wide (t:=208330752) (p:=69406835) (a:=2424) (b:=5670) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row337x2423l2424)
 (WideRows.Chain.leaf row337x2423l3424))
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2423l4424)
 (WideRows.Chain.leaf row337x2423l5424)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2424 : Span 17 337 2424 2437 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2437 : Span 17 337 2437 2438 :=
  Span.wide (t:=209534976) (p:=69807865) (a:=2438) (b:=5644) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row337x2437l2438)
 (WideRows.Chain.leaf row337x2437l3438))
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2437l4438)
 (WideRows.Chain.leaf row337x2437l5438)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2438 : Span 17 337 2438 2447 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2447 : Span 17 337 2447 2448 :=
  Span.wide (t:=210395136) (p:=70094315) (a:=2448) (b:=5626) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row337x2447l2448)
 (WideRows.Chain.leaf row337x2447l3448))
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2447l4448)
 (WideRows.Chain.leaf row337x2447l5448)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2448 : Span 17 337 2448 2459 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2459 : Span 17 337 2459 2460 :=
  Span.wide (t:=211427328) (p:=70438055) (a:=2460) (b:=5606) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row337x2459l2460)
 (WideRows.Chain.leaf row337x2459l3460))
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2459l4460)
 (WideRows.Chain.leaf row337x2459l5460)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2460 : Span 17 337 2460 2467 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2467 : Span 17 337 2467 2468 :=
  Span.wide (t:=212115456) (p:=70667215) (a:=2468) (b:=5592) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row337x2467l2468)
 (WideRows.Chain.leaf row337x2467l3468))
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2467l4468)
 (WideRows.Chain.leaf row337x2467l5468)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2468 : Span 17 337 2468 2473 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2473 : Span 17 337 2473 2474 :=
  Span.wide (t:=212631552) (p:=70839085) (a:=2474) (b:=5582) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row337x2473l2474)
 (WideRows.Chain.leaf row337x2473l3474))
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2473l4474)
 (WideRows.Chain.leaf row337x2473l5474)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2474 : Span 17 337 2474 2477 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2477 : Span 17 337 2477 2478 :=
  Span.wide (t:=212975616) (p:=70953665) (a:=2478) (b:=5575) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row337x2477l2478)
 (WideRows.Chain.leaf row337x2477l3478))
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2477l4478)
 (WideRows.Chain.leaf row337x2477l5478)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2478 : Span 17 337 2478 2503 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2503 : Span 17 337 2503 2504 :=
  Span.wide (t:=215212032) (p:=71698435) (a:=2504) (b:=5532) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.join (WideRows.Chain.leaf row337x2503l2504)
 (WideRows.Chain.leaf row337x2503l3504))
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2503l4504)
 (WideRows.Chain.leaf row337x2503l5504)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2504 : Span 17 337 2504 2539 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2539 : Span 17 337 2539 2540 :=
  Span.wide (t:=218308608) (p:=72729655) (a:=2540) (b:=5475) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2539l2540)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2539l3540)
 (WideRows.Chain.leaf row337x2539l4540)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2540 : Span 17 337 2540 2543 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2543 : Span 17 337 2543 2544 :=
  Span.wide (t:=218652672) (p:=72844235) (a:=2544) (b:=5468) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2543l2544)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2543l3544)
 (WideRows.Chain.leaf row337x2543l4544)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2544 : Span 17 337 2544 2549 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2549 : Span 17 337 2549 2550 :=
  Span.wide (t:=219168768) (p:=73016105) (a:=2550) (b:=5459) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2549l2550)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2549l3550)
 (WideRows.Chain.leaf row337x2549l4550)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2550 : Span 17 337 2550 2557 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2557 : Span 17 337 2557 2558 :=
  Span.wide (t:=219856896) (p:=73245265) (a:=2558) (b:=5447) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2557l2558)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2557l3558)
 (WideRows.Chain.leaf row337x2557l4558)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2558 : Span 17 337 2558 2579 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2579 : Span 17 337 2579 2580 :=
  Span.wide (t:=221749248) (p:=73875455) (a:=2580) (b:=5414) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2579l2580)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2579l3580)
 (WideRows.Chain.leaf row337x2579l4580)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2580 : Span 17 337 2580 2593 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2593 : Span 17 337 2593 2594 :=
  Span.wide (t:=222953472) (p:=74276485) (a:=2594) (b:=5394) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2593l2594)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2593l3594)
 (WideRows.Chain.leaf row337x2593l4594)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2594 : Span 17 337 2594 2609 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2609 : Span 17 337 2609 2610 :=
  Span.wide (t:=224329728) (p:=74734805) (a:=2610) (b:=5371) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2609l2610)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2609l3610)
 (WideRows.Chain.leaf row337x2609l4610)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2610 : Span 17 337 2610 2617 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2617 : Span 17 337 2617 2618 :=
  Span.wide (t:=225017856) (p:=74963965) (a:=2618) (b:=5360) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2617l2618)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2617l3618)
 (WideRows.Chain.leaf row337x2617l4618)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2618 : Span 17 337 2618 2633 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2633 : Span 17 337 2633 2634 :=
  Span.wide (t:=226394112) (p:=75422285) (a:=2634) (b:=5338) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2633l2634)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2633l3634)
 (WideRows.Chain.leaf row337x2633l4634)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2634 : Span 17 337 2634 2647 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2647 : Span 17 337 2647 2648 :=
  Span.wide (t:=227598336) (p:=75823315) (a:=2648) (b:=5319) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2647l2648)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2647l3648)
 (WideRows.Chain.leaf row337x2647l4648)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2648 : Span 17 337 2648 2657 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2657 : Span 17 337 2657 2658 :=
  Span.wide (t:=228458496) (p:=76109765) (a:=2658) (b:=5305) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2657l2658)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2657l3658)
 (WideRows.Chain.leaf row337x2657l4658)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2658 : Span 17 337 2658 2659 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2659 : Span 17 337 2659 2660 :=
  Span.wide (t:=228630528) (p:=76167055) (a:=2660) (b:=5303) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2659l2660)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2659l3660)
 (WideRows.Chain.leaf row337x2659l4660)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2660 : Span 17 337 2660 2663 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2663 : Span 17 337 2663 2664 :=
  Span.wide (t:=228974592) (p:=76281635) (a:=2664) (b:=5297) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2663l2664)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2663l3664)
 (WideRows.Chain.leaf row337x2663l4664)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2664 : Span 17 337 2664 2677 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2677 : Span 17 337 2677 2678 :=
  Span.wide (t:=230178816) (p:=76682665) (a:=2678) (b:=5279) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2677l2678)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2677l3678)
 (WideRows.Chain.leaf row337x2677l4678)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2678 : Span 17 337 2678 2683 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2683 : Span 17 337 2683 2684 :=
  Span.wide (t:=230694912) (p:=76854535) (a:=2684) (b:=5271) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2683l2684)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2683l3684)
 (WideRows.Chain.leaf row337x2683l4684)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2684 : Span 17 337 2684 2689 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2689 : Span 17 337 2689 2690 :=
  Span.wide (t:=231211008) (p:=77026405) (a:=2690) (b:=5264) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2689l2690)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2689l3690)
 (WideRows.Chain.leaf row337x2689l4690)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2690 : Span 17 337 2690 2693 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2693 : Span 17 337 2693 2694 :=
  Span.wide (t:=231555072) (p:=77140985) (a:=2694) (b:=5258) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2693l2694)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2693l3694)
 (WideRows.Chain.leaf row337x2693l4694)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2694 : Span 17 337 2694 2699 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2699 : Span 17 337 2699 2700 :=
  Span.wide (t:=232071168) (p:=77312855) (a:=2700) (b:=5251) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2699l2700)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2699l3700)
 (WideRows.Chain.leaf row337x2699l4700)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2700 : Span 17 337 2700 2707 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2707 : Span 17 337 2707 2708 :=
  Span.wide (t:=232759296) (p:=77542015) (a:=2708) (b:=5241) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2707l2708)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2707l3708)
 (WideRows.Chain.leaf row337x2707l4708)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2708 : Span 17 337 2708 2713 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2713 : Span 17 337 2713 2714 :=
  Span.wide (t:=233275392) (p:=77713885) (a:=2714) (b:=5233) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2713l2714)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2713l3714)
 (WideRows.Chain.leaf row337x2713l4714)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2714 : Span 17 337 2714 2719 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2719 : Span 17 337 2719 2720 :=
  Span.wide (t:=233791488) (p:=77885755) (a:=2720) (b:=5226) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2719l2720)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2719l3720)
 (WideRows.Chain.leaf row337x2719l4720)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2720 : Span 17 337 2720 2729 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2729 : Span 17 337 2729 2730 :=
  Span.wide (t:=234651648) (p:=78172205) (a:=2730) (b:=5214) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2729l2730)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2729l3730)
 (WideRows.Chain.leaf row337x2729l4730)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2730 : Span 17 337 2730 2749 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2749 : Span 17 337 2749 2750 :=
  Span.wide (t:=236371968) (p:=78745105) (a:=2750) (b:=5190) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2749l2750)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2749l3750)
 (WideRows.Chain.leaf row337x2749l4750)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2750 : Span 17 337 2750 2753 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2753 : Span 17 337 2753 2754 :=
  Span.wide (t:=236716032) (p:=78859685) (a:=2754) (b:=5185) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2753l2754)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2753l3754)
 (WideRows.Chain.leaf row337x2753l4754)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2754 : Span 17 337 2754 2767 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2767 : Span 17 337 2767 2768 :=
  Span.wide (t:=237920256) (p:=79260715) (a:=2768) (b:=5169) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2767l2768)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2767l3768)
 (WideRows.Chain.leaf row337x2767l4768)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2768 : Span 17 337 2768 2777 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2777 : Span 17 337 2777 2778 :=
  Span.wide (t:=238780416) (p:=79547165) (a:=2778) (b:=5157) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2777l2778)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2777l3778)
 (WideRows.Chain.leaf row337x2777l4778)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2778 : Span 17 337 2778 2797 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2797 : Span 17 337 2797 2798 :=
  Span.wide (t:=240500736) (p:=80120065) (a:=2798) (b:=5134) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2797l2798)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2797l3798)
 (WideRows.Chain.leaf row337x2797l4798)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2798 : Span 17 337 2798 2803 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2803 : Span 17 337 2803 2804 :=
  Span.wide (t:=241016832) (p:=80291935) (a:=2804) (b:=5128) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2803l2804)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2803l3804)
 (WideRows.Chain.leaf row337x2803l4804)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2804 : Span 17 337 2804 2819 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2819 : Span 17 337 2819 2820 :=
  Span.wide (t:=242393088) (p:=80750255) (a:=2820) (b:=5110) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2819l2820)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2819l3820)
 (WideRows.Chain.leaf row337x2819l4820)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2820 : Span 17 337 2820 2833 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2833 : Span 17 337 2833 2834 :=
  Span.wide (t:=243597312) (p:=81151285) (a:=2834) (b:=5095) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2833l2834)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2833l3834)
 (WideRows.Chain.leaf row337x2833l4834)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2834 : Span 17 337 2834 2837 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2837 : Span 17 337 2837 2838 :=
  Span.wide (t:=243941376) (p:=81265865) (a:=2838) (b:=5090) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2837l2838)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2837l3838)
 (WideRows.Chain.leaf row337x2837l4838)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2838 : Span 17 337 2838 2843 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2843 : Span 17 337 2843 2844 :=
  Span.wide (t:=244457472) (p:=81437735) (a:=2844) (b:=5084) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2843l2844)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2843l3844)
 (WideRows.Chain.leaf row337x2843l4844)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2844 : Span 17 337 2844 2879 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2879 : Span 17 337 2879 2880 :=
  Span.wide (t:=247554048) (p:=82468955) (a:=2880) (b:=5046) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2879l2880)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2879l3880)
 (WideRows.Chain.leaf row337x2879l4880)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2880 : Span 17 337 2880 2887 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2887 : Span 17 337 2887 2888 :=
  Span.wide (t:=248242176) (p:=82698115) (a:=2888) (b:=5038) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2887l2888)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2887l3888)
 (WideRows.Chain.leaf row337x2887l4888)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2888 : Span 17 337 2888 2897 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2897 : Span 17 337 2897 2898 :=
  Span.wide (t:=249102336) (p:=82984565) (a:=2898) (b:=5028) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2897l2898)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2897l3898)
 (WideRows.Chain.leaf row337x2897l4898)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2898 : Span 17 337 2898 2903 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2903 : Span 17 337 2903 2904 :=
  Span.wide (t:=249618432) (p:=83156435) (a:=2904) (b:=5022) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2903l2904)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2903l3904)
 (WideRows.Chain.leaf row337x2903l4904)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2904 : Span 17 337 2904 2909 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2909 : Span 17 337 2909 2910 :=
  Span.wide (t:=250134528) (p:=83328305) (a:=2910) (b:=5016) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2909l2910)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2909l3910)
 (WideRows.Chain.leaf row337x2909l4910)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2910 : Span 17 337 2910 2917 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2917 : Span 17 337 2917 2918 :=
  Span.wide (t:=250822656) (p:=83557465) (a:=2918) (b:=5008) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2917l2918)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2917l3918)
 (WideRows.Chain.leaf row337x2917l4918)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2918 : Span 17 337 2918 2927 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2927 : Span 17 337 2927 2928 :=
  Span.wide (t:=251682816) (p:=83843915) (a:=2928) (b:=4998) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2927l2928)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2927l3928)
 (WideRows.Chain.leaf row337x2927l4928)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2928 : Span 17 337 2928 2939 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2939 : Span 17 337 2939 2940 :=
  Span.wide (t:=252715008) (p:=84187655) (a:=2940) (b:=4987) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2939l2940)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2939l3940)
 (WideRows.Chain.leaf row337x2939l4940)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2940 : Span 17 337 2940 2953 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2953 : Span 17 337 2953 2954 :=
  Span.wide (t:=253919232) (p:=84588685) (a:=2954) (b:=4974) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2953l2954)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2953l3954)
 (WideRows.Chain.leaf row337x2953l4954)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2954 : Span 17 337 2954 2957 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2957 : Span 17 337 2957 2958 :=
  Span.wide (t:=254263296) (p:=84703265) (a:=2958) (b:=4970) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2957l2958)
 (WideRows.Chain.join (WideRows.Chain.leaf row337x2957l3958)
 (WideRows.Chain.leaf row337x2957l4958)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2958 : Span 17 337 2958 2963 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2963 : Span 17 337 2963 2964 :=
  Span.wide (t:=254779392) (p:=84875135) (a:=2964) (b:=4964) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2963l2964)
 (WideRows.Chain.leaf row337x2963l3964))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2964 : Span 17 337 2964 2969 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2969 : Span 17 337 2969 2970 :=
  Span.wide (t:=255295488) (p:=85047005) (a:=2970) (b:=4959) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2969l2970)
 (WideRows.Chain.leaf row337x2969l3970))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2970 : Span 17 337 2970 2999 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece2999 : Span 17 337 2999 3000 :=
  Span.wide (t:=257875968) (p:=85906355) (a:=3000) (b:=4931) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x2999l3000)
 (WideRows.Chain.leaf row337x2999l4000))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3000 : Span 17 337 3000 3019 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3019 : Span 17 337 3019 3020 :=
  Span.wide (t:=259596288) (p:=86479255) (a:=3020) (b:=4913) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x3019l3020)
 (WideRows.Chain.leaf row337x3019l4020))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3020 : Span 17 337 3020 3023 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3023 : Span 17 337 3023 3024 :=
  Span.wide (t:=259940352) (p:=86593835) (a:=3024) (b:=4910) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x3023l3024)
 (WideRows.Chain.leaf row337x3023l4024))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3024 : Span 17 337 3024 3037 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3037 : Span 17 337 3037 3038 :=
  Span.wide (t:=261144576) (p:=86994865) (a:=3038) (b:=4898) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x3037l3038)
 (WideRows.Chain.leaf row337x3037l4038))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3038 : Span 17 337 3038 3049 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3049 : Span 17 337 3049 3050 :=
  Span.wide (t:=262176768) (p:=87338605) (a:=3050) (b:=4887) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x3049l3050)
 (WideRows.Chain.leaf row337x3049l4050))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3050 : Span 17 337 3050 3067 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3067 : Span 17 337 3067 3068 :=
  Span.wide (t:=263725056) (p:=87854215) (a:=3068) (b:=4872) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x3067l3068)
 (WideRows.Chain.leaf row337x3067l4068))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3068 : Span 17 337 3068 3079 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3079 : Span 17 337 3079 3080 :=
  Span.wide (t:=264757248) (p:=88197955) (a:=3080) (b:=4862) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x3079l3080)
 (WideRows.Chain.leaf row337x3079l4080))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3080 : Span 17 337 3080 3083 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3083 : Span 17 337 3083 3084 :=
  Span.wide (t:=265101312) (p:=88312535) (a:=3084) (b:=4859) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x3083l3084)
 (WideRows.Chain.leaf row337x3083l4084))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3084 : Span 17 337 3084 3089 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3089 : Span 17 337 3089 3090 :=
  Span.wide (t:=265617408) (p:=88484405) (a:=3090) (b:=4854) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x3089l3090)
 (WideRows.Chain.leaf row337x3089l4090))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3090 : Span 17 337 3090 3109 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3109 : Span 17 337 3109 3110 :=
  Span.wide (t:=267337728) (p:=89057305) (a:=3110) (b:=4837) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x3109l3110)
 (WideRows.Chain.leaf row337x3109l4110))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3110 : Span 17 337 3110 3119 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3119 : Span 17 337 3119 3120 :=
  Span.wide (t:=268197888) (p:=89343755) (a:=3120) (b:=4829) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x3119l3120)
 (WideRows.Chain.leaf row337x3119l4120))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3120 : Span 17 337 3120 3137 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3137 : Span 17 337 3137 3138 :=
  Span.wide (t:=269746176) (p:=89859365) (a:=3138) (b:=4815) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x3137l3138)
 (WideRows.Chain.leaf row337x3137l4138))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3138 : Span 17 337 3138 3167 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3167 : Span 17 337 3167 3168 :=
  Span.wide (t:=272326656) (p:=90718715) (a:=3168) (b:=4792) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x3167l3168)
 (WideRows.Chain.leaf row337x3167l4168))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3168 : Span 17 337 3168 3169 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3169 : Span 17 337 3169 3170 :=
  Span.wide (t:=272498688) (p:=90776005) (a:=3170) (b:=4790) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x3169l3170)
 (WideRows.Chain.leaf row337x3169l4170))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3170 : Span 17 337 3170 3187 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3187 : Span 17 337 3187 3188 :=
  Span.wide (t:=274046976) (p:=91291615) (a:=3188) (b:=4777) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x3187l3188)
 (WideRows.Chain.leaf row337x3187l4188))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3188 : Span 17 337 3188 3203 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3203 : Span 17 337 3203 3204 :=
  Span.wide (t:=275423232) (p:=91749935) (a:=3204) (b:=4765) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x3203l3204)
 (WideRows.Chain.leaf row337x3203l4204))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3204 : Span 17 337 3204 3209 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3209 : Span 17 337 3209 3210 :=
  Span.wide (t:=275939328) (p:=91921805) (a:=3210) (b:=4760) (by unfold WideRows.Certifies; decide +kernel)
  (WideRows.Chain.join (WideRows.Chain.leaf row337x3209l3210)
 (WideRows.Chain.leaf row337x3209l4210))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem piece3210 : Span 17 337 3210 3211 :=
  emptyByGcd (by decide) (by decide) (by decide +kernel)

end Conjectures.OddPerfect.ZelinskyZ12Tail337Part1069Part3211
