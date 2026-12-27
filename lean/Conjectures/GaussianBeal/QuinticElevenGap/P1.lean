import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 4+2i, 4+3i, 4+4i, 5+0i, 5+1i, 5+2i, 5+3i, 5+4i, 5+5i, 6+0i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g4_2 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 40139601664⟩,
  ⟨37, 31, 10, 10742514593⟩,
  ⟨61, 11, 9, 1492383756749522590⟩,
  ⟨61, 50, 9, 1603271122103063098⟩,
  ⟨73, 27, 9, 2808880319038849756872⟩,
  ⟨73, 46, 9, 1939225320601191276686⟩,
  ⟨97, 22, 9, 90759506429972815969912382660⟩,
  ⟨97, 75, 9, 79800046049467778137407386132⟩,
  ⟨109, 33, 8, 270488834809631834163268087287172⟩,
  ⟨109, 76, 8, 71052305476728445900742673697280⟩,
  ⟨157, 28, 8, 158800645465641717055162248972309573468575369860⟩,
  ⟨157, 129, 8, 161828368952207117777248865154734591293585371138⟩,
  ⟨181, 19, 8, 829983118426033496467124721666344907769751850217588705⟩,
  ⟨181, 162, 8, 808497592943986612962760419347855823932221679981303904⟩,
  ⟨193, 81, 8, 3250450894832917822237885447861523466068382073291394270469⟩,
  ⟨193, 112, 8, 7077172787770423005847598405861501507827649626137527477347⟩,
  ⟨229, 107, 7, 55548795411446567733151430744434159663800756791745150153176893497353⟩]

def l4_2 : List (Nat × Nat) := []

theorem a4_2 : (g4_2).all (G33.approved 4 2 11) = true := by decide +kernel

theorem s4_2_0 : G33.spanB (G33.checked g4_2 l4_2) 0 128 = true := by decide +kernel

theorem s4_2_128 : G33.spanB (G33.checked g4_2 l4_2) 128 128 = true := by decide +kernel

theorem s4_2_256 : G33.spanB (G33.checked g4_2 l4_2) 256 128 = true := by decide +kernel

theorem s4_2_384 : G33.spanB (G33.checked g4_2 l4_2) 384 128 = true := by decide +kernel

theorem s4_2_512 : G33.spanB (G33.checked g4_2 l4_2) 512 128 = true := by decide +kernel

theorem s4_2_640 : G33.spanB (G33.checked g4_2 l4_2) 640 128 = true := by decide +kernel

theorem s4_2_768 : G33.spanB (G33.checked g4_2 l4_2) 768 128 = true := by decide +kernel

theorem s4_2_896 : G33.spanB (G33.checked g4_2 l4_2) 896 128 = true := by decide +kernel

theorem s4_2_1024 : G33.spanB (G33.checked g4_2 l4_2) 1024 128 = true := by decide +kernel

theorem s4_2_1152 : G33.spanB (G33.checked g4_2 l4_2) 1152 128 = true := by decide +kernel

theorem s4_2_1280 : G33.spanB (G33.checked g4_2 l4_2) 1280 128 = true := by decide +kernel

theorem s4_2_1408 : G33.spanB (G33.checked g4_2 l4_2) 1408 128 = true := by decide +kernel

theorem s4_2_1536 : G33.spanB (G33.checked g4_2 l4_2) 1536 128 = true := by decide +kernel

theorem e4_2 : ∀ j, j < 1664 → G33.checked g4_2 l4_2 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s4_2_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s4_2_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s4_2_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s4_2_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s4_2_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s4_2_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s4_2_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s4_2_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s4_2_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s4_2_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s4_2_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s4_2_1408 (by omega) (by omega)
  exact G33.readSpan s4_2_1536 (by omega) (by omega)

theorem shut4_2 : G33.Shut 11 (4, 2) :=
  G33.finish (G33.packCert g4_2 a4_2 e4_2) (by
    intro t ht
    simp [l4_2] at ht)

def g4_3 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 9742504996⟩,
  ⟨37, 31, 10, 1393975625⟩,
  ⟨61, 11, 9, 541141263267657367⟩,
  ⟨61, 50, 9, 1063567616133453526⟩,
  ⟨73, 27, 9, 609089407597419709724⟩,
  ⟨73, 46, 9, 1721965954347017982722⟩,
  ⟨97, 22, 9, 13661774442040416696836605057⟩,
  ⟨97, 75, 9, 12392103946405933399121402696⟩,
  ⟨109, 33, 8, 397979161447889630890724368319836⟩,
  ⟨109, 76, 8, 447813113775751045174121944125826⟩,
  ⟨157, 28, 8, 1918005709018500718521825308562672352757862912⟩,
  ⟨157, 129, 8, 54336119923456775618721436165909693437307404390⟩,
  ⟨181, 19, 8, 24988756246849090777736397533163361998864852236485126⟩,
  ⟨181, 162, 8, 503423014414298073017204255576087166807972859082702896⟩,
  ⟨193, 81, 8, 4174231846960473948453543516639639825914012515814518905446⟩,
  ⟨193, 112, 8, 9317784859275729231352399089305123684860254845392790956548⟩,
  ⟨229, 107, 7, 328170926365449331647577228589553186837722364283800674182055311363072⟩,
  ⟨229, 122, 7, 1900786009329024676837785161249083544471451960201213553150319926629⟩]

def l4_3 : List (Nat × Nat) := []

theorem a4_3 : (g4_3).all (G33.approved 4 3 11) = true := by decide +kernel

theorem s4_3_0 : G33.spanB (G33.checked g4_3 l4_3) 0 128 = true := by decide +kernel

theorem s4_3_128 : G33.spanB (G33.checked g4_3 l4_3) 128 128 = true := by decide +kernel

theorem s4_3_256 : G33.spanB (G33.checked g4_3 l4_3) 256 128 = true := by decide +kernel

theorem s4_3_384 : G33.spanB (G33.checked g4_3 l4_3) 384 128 = true := by decide +kernel

theorem s4_3_512 : G33.spanB (G33.checked g4_3 l4_3) 512 128 = true := by decide +kernel

theorem s4_3_640 : G33.spanB (G33.checked g4_3 l4_3) 640 128 = true := by decide +kernel

theorem s4_3_768 : G33.spanB (G33.checked g4_3 l4_3) 768 128 = true := by decide +kernel

theorem s4_3_896 : G33.spanB (G33.checked g4_3 l4_3) 896 128 = true := by decide +kernel

theorem s4_3_1024 : G33.spanB (G33.checked g4_3 l4_3) 1024 128 = true := by decide +kernel

theorem s4_3_1152 : G33.spanB (G33.checked g4_3 l4_3) 1152 128 = true := by decide +kernel

theorem s4_3_1280 : G33.spanB (G33.checked g4_3 l4_3) 1280 128 = true := by decide +kernel

theorem s4_3_1408 : G33.spanB (G33.checked g4_3 l4_3) 1408 128 = true := by decide +kernel

theorem s4_3_1536 : G33.spanB (G33.checked g4_3 l4_3) 1536 128 = true := by decide +kernel

theorem e4_3 : ∀ j, j < 1664 → G33.checked g4_3 l4_3 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s4_3_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s4_3_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s4_3_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s4_3_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s4_3_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s4_3_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s4_3_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s4_3_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s4_3_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s4_3_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s4_3_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s4_3_1408 (by omega) (by omega)
  exact G33.readSpan s4_3_1536 (by omega) (by omega)

theorem shut4_3 : G33.Shut 11 (4, 3) :=
  G33.finish (G33.packCert g4_3 a4_3 e4_3) (by
    intro t ht
    simp [l4_3] at ht)

def g4_4 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 92646592514⟩,
  ⟨37, 31, 10, 36777329870⟩,
  ⟨61, 11, 9, 217268926794037552⟩,
  ⟨61, 50, 9, 1790210581310342348⟩,
  ⟨73, 27, 9, 4983071160895038410896⟩,
  ⟨73, 46, 9, 4870491368889959854168⟩,
  ⟨97, 22, 9, 108479940831253760641556534928⟩,
  ⟨97, 75, 9, 40571903547513000413546053908⟩,
  ⟨109, 33, 8, 490633186908719840535977849264373⟩,
  ⟨109, 76, 8, 182543594197622043440820194031671⟩,
  ⟨157, 28, 8, 39305602431808642509169142266548412942443961377⟩,
  ⟨157, 129, 8, 140574293957344065062580285532957594383249622793⟩,
  ⟨181, 19, 8, 98132911268077969671666835421135156374143831973118466⟩,
  ⟨181, 162, 8, 2698797794019514690363029343456484925206068493218089172⟩,
  ⟨193, 81, 8, 276358340285212857102175375908041801963690698348133744906⟩,
  ⟨193, 112, 8, 214762172195263951072718368293061436734757097853062087726⟩,
  ⟨229, 107, 7, 270339551695438631328287649694550652222957335426754522353341475979267⟩]

def l4_4 : List (Nat × Nat) := [(13339, 13275), (13275, 13339)]

theorem a4_4 : (g4_4).all (G33.approved 4 4 11) = true := by decide +kernel

theorem s4_4_0 : G33.spanB (G33.checked g4_4 l4_4) 0 128 = true := by decide +kernel

theorem s4_4_128 : G33.spanB (G33.checked g4_4 l4_4) 128 128 = true := by decide +kernel

theorem s4_4_256 : G33.spanB (G33.checked g4_4 l4_4) 256 128 = true := by decide +kernel

theorem s4_4_384 : G33.spanB (G33.checked g4_4 l4_4) 384 128 = true := by decide +kernel

theorem s4_4_512 : G33.spanB (G33.checked g4_4 l4_4) 512 128 = true := by decide +kernel

theorem s4_4_640 : G33.spanB (G33.checked g4_4 l4_4) 640 128 = true := by decide +kernel

theorem s4_4_768 : G33.spanB (G33.checked g4_4 l4_4) 768 128 = true := by decide +kernel

theorem s4_4_896 : G33.spanB (G33.checked g4_4 l4_4) 896 128 = true := by decide +kernel

theorem s4_4_1024 : G33.spanB (G33.checked g4_4 l4_4) 1024 128 = true := by decide +kernel

theorem s4_4_1152 : G33.spanB (G33.checked g4_4 l4_4) 1152 128 = true := by decide +kernel

theorem s4_4_1280 : G33.spanB (G33.checked g4_4 l4_4) 1280 128 = true := by decide +kernel

theorem s4_4_1408 : G33.spanB (G33.checked g4_4 l4_4) 1408 128 = true := by decide +kernel

theorem s4_4_1536 : G33.spanB (G33.checked g4_4 l4_4) 1536 128 = true := by decide +kernel

theorem e4_4 : ∀ j, j < 1664 → G33.checked g4_4 l4_4 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s4_4_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s4_4_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s4_4_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s4_4_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s4_4_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s4_4_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s4_4_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s4_4_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s4_4_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s4_4_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s4_4_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s4_4_1408 (by omega) (by omega)
  exact G33.readSpan s4_4_1536 (by omega) (by omega)

theorem shut4_4 : G33.Shut 11 (4, 4) :=
  G33.finish (G33.packCert g4_4 a4_4 e4_4) (by
    intro t ht
    simp only [l4_4, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl
    · unfold G33.Costs; exact ⟨0, -8, by norm_num, by norm_num⟩
    · unfold G33.Costs; exact ⟨0, 8, by norm_num, by norm_num⟩)

def g5_0 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 29356015634⟩,
  ⟨37, 31, 10, 29356015634⟩,
  ⟨61, 11, 9, 468520613507764870⟩,
  ⟨61, 50, 9, 468520613507764870⟩,
  ⟨73, 27, 9, 2704211633350644011086⟩,
  ⟨73, 46, 9, 2704211633350644011086⟩,
  ⟨97, 22, 9, 11663419868496300269275219434⟩,
  ⟨97, 75, 9, 11663419868496300269275219434⟩,
  ⟨109, 33, 8, 53727217064463888612655575110916⟩,
  ⟨109, 76, 8, 53727217064463888612655575110916⟩,
  ⟨157, 28, 8, 171312584775723229658651963909861141244772618288⟩,
  ⟨157, 129, 8, 171312584775723229658651963909861141244772618288⟩,
  ⟨181, 19, 8, 48662501067352160436090355212018296692052883270864641⟩,
  ⟨181, 162, 8, 48662501067352160436090355212018296692052883270864641⟩,
  ⟨193, 81, 8, 3268087421155552635273902008966981111267324150845737844354⟩,
  ⟨193, 112, 8, 3268087421155552635273902008966981111267324150845737844354⟩,
  ⟨229, 107, 7, 1283589971412933163837739706056981799276150361632803215430485942478⟩,
  ⟨229, 122, 7, 1283589971412933163837739706056981799276150361632803215430485942478⟩]

def l5_0 : List (Nat × Nat) := [(11547, 13307)]

theorem a5_0 : (g5_0).all (G33.approved 5 0 11) = true := by decide +kernel

theorem s5_0_0 : G33.spanB (G33.checked g5_0 l5_0) 0 128 = true := by decide +kernel

theorem s5_0_128 : G33.spanB (G33.checked g5_0 l5_0) 128 128 = true := by decide +kernel

theorem s5_0_256 : G33.spanB (G33.checked g5_0 l5_0) 256 128 = true := by decide +kernel

theorem s5_0_384 : G33.spanB (G33.checked g5_0 l5_0) 384 128 = true := by decide +kernel

theorem s5_0_512 : G33.spanB (G33.checked g5_0 l5_0) 512 128 = true := by decide +kernel

theorem s5_0_640 : G33.spanB (G33.checked g5_0 l5_0) 640 128 = true := by decide +kernel

theorem s5_0_768 : G33.spanB (G33.checked g5_0 l5_0) 768 128 = true := by decide +kernel

theorem s5_0_896 : G33.spanB (G33.checked g5_0 l5_0) 896 128 = true := by decide +kernel

theorem s5_0_1024 : G33.spanB (G33.checked g5_0 l5_0) 1024 128 = true := by decide +kernel

theorem s5_0_1152 : G33.spanB (G33.checked g5_0 l5_0) 1152 128 = true := by decide +kernel

theorem s5_0_1280 : G33.spanB (G33.checked g5_0 l5_0) 1280 128 = true := by decide +kernel

theorem s5_0_1408 : G33.spanB (G33.checked g5_0 l5_0) 1408 128 = true := by decide +kernel

theorem s5_0_1536 : G33.spanB (G33.checked g5_0 l5_0) 1536 128 = true := by decide +kernel

theorem e5_0 : ∀ j, j < 1664 → G33.checked g5_0 l5_0 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s5_0_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s5_0_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s5_0_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s5_0_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s5_0_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s5_0_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s5_0_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s5_0_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s5_0_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s5_0_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s5_0_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s5_0_1408 (by omega) (by omega)
  exact G33.readSpan s5_0_1536 (by omega) (by omega)

theorem shut5_0 : G33.Shut 11 (5, 0) :=
  G33.finish (G33.packCert g5_0 a5_0 e5_0) (by
    intro t ht
    simp only [l5_0, List.mem_cons, List.mem_nil_iff, or_false] at ht
    subst ht
    · unfold G33.Costs; exact ⟨-352, 0, by norm_num, by norm_num⟩)

def g5_1 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 18260110379⟩,
  ⟨37, 31, 10, 104258352273⟩,
  ⟨61, 11, 9, 289180989854859826⟩,
  ⟨61, 50, 9, 12790083061022752⟩,
  ⟨73, 27, 9, 4769709749097488486942⟩,
  ⟨73, 46, 9, 120606546741086521527⟩,
  ⟨97, 22, 9, 1407690537185491805625159889⟩,
  ⟨97, 75, 9, 3880077524239547239233259908⟩,
  ⟨109, 33, 8, 11558696226195661618262321561913⟩,
  ⟨109, 76, 8, 324803369488570788625938003758084⟩,
  ⟨157, 28, 8, 108861851398643915791708850944298119122343189820⟩,
  ⟨157, 129, 8, 68745673869117350613478856764863451465144897037⟩,
  ⟨181, 19, 8, 289612817228668217978422486522393428274382363141940874⟩,
  ⟨181, 162, 8, 12092844741756913115213456356567457679268430352534754⟩,
  ⟨193, 81, 8, 537194342145209735184636368959082173073885575612029010436⟩,
  ⟨193, 112, 8, 4708465565306330144720990574748698375522480980429436432413⟩,
  ⟨229, 107, 7, 377860556662503836493177706857140453845019171646274428684230176407584⟩,
  ⟨229, 122, 7, 489105030967362260707970080881089827363918187048278014314130549921568⟩]

def l5_1 : List (Nat × Nat) := []

theorem a5_1 : (g5_1).all (G33.approved 5 1 11) = true := by decide +kernel

theorem s5_1_0 : G33.spanB (G33.checked g5_1 l5_1) 0 128 = true := by decide +kernel

theorem s5_1_128 : G33.spanB (G33.checked g5_1 l5_1) 128 128 = true := by decide +kernel

theorem s5_1_256 : G33.spanB (G33.checked g5_1 l5_1) 256 128 = true := by decide +kernel

theorem s5_1_384 : G33.spanB (G33.checked g5_1 l5_1) 384 128 = true := by decide +kernel

theorem s5_1_512 : G33.spanB (G33.checked g5_1 l5_1) 512 128 = true := by decide +kernel

theorem s5_1_640 : G33.spanB (G33.checked g5_1 l5_1) 640 128 = true := by decide +kernel

theorem s5_1_768 : G33.spanB (G33.checked g5_1 l5_1) 768 128 = true := by decide +kernel

theorem s5_1_896 : G33.spanB (G33.checked g5_1 l5_1) 896 128 = true := by decide +kernel

theorem s5_1_1024 : G33.spanB (G33.checked g5_1 l5_1) 1024 128 = true := by decide +kernel

theorem s5_1_1152 : G33.spanB (G33.checked g5_1 l5_1) 1152 128 = true := by decide +kernel

theorem s5_1_1280 : G33.spanB (G33.checked g5_1 l5_1) 1280 128 = true := by decide +kernel

theorem s5_1_1408 : G33.spanB (G33.checked g5_1 l5_1) 1408 128 = true := by decide +kernel

theorem s5_1_1536 : G33.spanB (G33.checked g5_1 l5_1) 1536 128 = true := by decide +kernel

theorem e5_1 : ∀ j, j < 1664 → G33.checked g5_1 l5_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s5_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s5_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s5_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s5_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s5_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s5_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s5_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s5_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s5_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s5_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s5_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s5_1_1408 (by omega) (by omega)
  exact G33.readSpan s5_1_1536 (by omega) (by omega)

theorem shut5_1 : G33.Shut 11 (5, 1) :=
  G33.finish (G33.packCert g5_1 a5_1 e5_1) (by
    intro t ht
    simp [l5_1] at ht)

def g5_2 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 36777329870⟩,
  ⟨37, 31, 10, 71555327024⟩,
  ⟨61, 11, 9, 1239618005210603529⟩,
  ⟨61, 50, 9, 669198516234592352⟩,
  ⟨73, 27, 9, 2836197050213879858262⟩,
  ⟨73, 46, 9, 2071387388616267469833⟩,
  ⟨97, 22, 9, 43511998684271588259557345938⟩,
  ⟨97, 75, 9, 24784922938697845911251543170⟩,
  ⟨109, 33, 8, 144536968535114454138942629995073⟩,
  ⟨109, 76, 8, 174959542040213265832536644378660⟩,
  ⟨157, 28, 8, 114453014573225049127687875119285278766817944360⟩,
  ⟨157, 129, 8, 94569191828787693802235651248317410727076638292⟩,
  ⟨181, 19, 8, 2318270811853987115747444463242098646214987756261610564⟩,
  ⟨181, 162, 8, 682916611129769319596486826499229154234765346908709082⟩,
  ⟨193, 81, 8, 1976650625004324670140817307355431229896016879044295428140⟩,
  ⟨193, 112, 8, 4386591195813432583129894793085434089243968672980326679568⟩,
  ⟨229, 107, 7, 503882629238683695230965448801986297583385547758172032411544182333448⟩]

def l5_2 : List (Nat × Nat) := []

theorem a5_2 : (g5_2).all (G33.approved 5 2 11) = true := by decide +kernel

theorem s5_2_0 : G33.spanB (G33.checked g5_2 l5_2) 0 128 = true := by decide +kernel

theorem s5_2_128 : G33.spanB (G33.checked g5_2 l5_2) 128 128 = true := by decide +kernel

theorem s5_2_256 : G33.spanB (G33.checked g5_2 l5_2) 256 128 = true := by decide +kernel

theorem s5_2_384 : G33.spanB (G33.checked g5_2 l5_2) 384 128 = true := by decide +kernel

theorem s5_2_512 : G33.spanB (G33.checked g5_2 l5_2) 512 128 = true := by decide +kernel

theorem s5_2_640 : G33.spanB (G33.checked g5_2 l5_2) 640 128 = true := by decide +kernel

theorem s5_2_768 : G33.spanB (G33.checked g5_2 l5_2) 768 128 = true := by decide +kernel

theorem s5_2_896 : G33.spanB (G33.checked g5_2 l5_2) 896 128 = true := by decide +kernel

theorem s5_2_1024 : G33.spanB (G33.checked g5_2 l5_2) 1024 128 = true := by decide +kernel

theorem s5_2_1152 : G33.spanB (G33.checked g5_2 l5_2) 1152 128 = true := by decide +kernel

theorem s5_2_1280 : G33.spanB (G33.checked g5_2 l5_2) 1280 128 = true := by decide +kernel

theorem s5_2_1408 : G33.spanB (G33.checked g5_2 l5_2) 1408 128 = true := by decide +kernel

theorem s5_2_1536 : G33.spanB (G33.checked g5_2 l5_2) 1536 128 = true := by decide +kernel

theorem e5_2 : ∀ j, j < 1664 → G33.checked g5_2 l5_2 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s5_2_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s5_2_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s5_2_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s5_2_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s5_2_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s5_2_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s5_2_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s5_2_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s5_2_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s5_2_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s5_2_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s5_2_1408 (by omega) (by omega)
  exact G33.readSpan s5_2_1536 (by omega) (by omega)

theorem shut5_2 : G33.Shut 11 (5, 2) :=
  G33.finish (G33.packCert g5_2 a5_2 e5_2) (by
    intro t ht
    simp [l5_2] at ht)

def g5_3 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 1393975625⟩,
  ⟨37, 31, 10, 96276644108⟩,
  ⟨61, 11, 9, 1276035479590248621⟩,
  ⟨61, 50, 9, 883277358914093651⟩,
  ⟨73, 27, 9, 1125416351094983473172⟩,
  ⟨73, 46, 9, 2658639180022775181469⟩,
  ⟨97, 22, 9, 54481471383953123584844139558⟩,
  ⟨97, 75, 9, 91803207086048836858889118804⟩,
  ⟨109, 33, 8, 165609965215303046218118834755920⟩,
  ⟨109, 76, 8, 1836796260603988185217880916624⟩,
  ⟨157, 28, 8, 149666142023599952980044794337085626587173390532⟩,
  ⟨157, 129, 8, 24147184450962385260656806221453871456652106051⟩,
  ⟨181, 19, 8, 246246025593207103913848564552318578873979138553772842⟩,
  ⟨181, 162, 8, 2895015815181179545172378364644196132035365170318341208⟩,
  ⟨193, 81, 8, 9576055875681097048257147374311644569012831610943047843976⟩,
  ⟨193, 112, 8, 11801772900886955882023848948425137396746428377867830493218⟩,
  ⟨229, 107, 7, 20598948319136765712624646788587013068390513480695467963140333021292⟩]

def l5_3 : List (Nat × Nat) := []

theorem a5_3 : (g5_3).all (G33.approved 5 3 11) = true := by decide +kernel

theorem s5_3_0 : G33.spanB (G33.checked g5_3 l5_3) 0 128 = true := by decide +kernel

theorem s5_3_128 : G33.spanB (G33.checked g5_3 l5_3) 128 128 = true := by decide +kernel

theorem s5_3_256 : G33.spanB (G33.checked g5_3 l5_3) 256 128 = true := by decide +kernel

theorem s5_3_384 : G33.spanB (G33.checked g5_3 l5_3) 384 128 = true := by decide +kernel

theorem s5_3_512 : G33.spanB (G33.checked g5_3 l5_3) 512 128 = true := by decide +kernel

theorem s5_3_640 : G33.spanB (G33.checked g5_3 l5_3) 640 128 = true := by decide +kernel

theorem s5_3_768 : G33.spanB (G33.checked g5_3 l5_3) 768 128 = true := by decide +kernel

theorem s5_3_896 : G33.spanB (G33.checked g5_3 l5_3) 896 128 = true := by decide +kernel

theorem s5_3_1024 : G33.spanB (G33.checked g5_3 l5_3) 1024 128 = true := by decide +kernel

theorem s5_3_1152 : G33.spanB (G33.checked g5_3 l5_3) 1152 128 = true := by decide +kernel

theorem s5_3_1280 : G33.spanB (G33.checked g5_3 l5_3) 1280 128 = true := by decide +kernel

theorem s5_3_1408 : G33.spanB (G33.checked g5_3 l5_3) 1408 128 = true := by decide +kernel

theorem s5_3_1536 : G33.spanB (G33.checked g5_3 l5_3) 1536 128 = true := by decide +kernel

theorem e5_3 : ∀ j, j < 1664 → G33.checked g5_3 l5_3 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s5_3_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s5_3_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s5_3_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s5_3_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s5_3_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s5_3_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s5_3_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s5_3_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s5_3_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s5_3_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s5_3_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s5_3_1408 (by omega) (by omega)
  exact G33.readSpan s5_3_1536 (by omega) (by omega)

theorem shut5_3 : G33.Shut 11 (5, 3) :=
  G33.finish (G33.packCert g5_3 a5_3 e5_3) (by
    intro t ht
    simp [l5_3] at ht)

def g5_4 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 10742514593⟩,
  ⟨37, 31, 10, 20804803056⟩,
  ⟨61, 11, 9, 216317917686509568⟩,
  ⟨61, 50, 9, 298751078958105122⟩,
  ⟨73, 27, 9, 526495861070182812448⟩,
  ⟨73, 46, 9, 1411248103568632422181⟩,
  ⟨97, 22, 9, 52634241268127122303295240880⟩,
  ⟨97, 75, 9, 20440678486120149003908060548⟩,
  ⟨109, 33, 8, 163247189732901579739091899412482⟩,
  ⟨109, 76, 8, 164993530962488505303767445948224⟩,
  ⟨157, 28, 8, 99296886301335325892503439994171339904884376228⟩,
  ⟨157, 129, 8, 166632719817047675010651417659030275135517065608⟩,
  ⟨181, 19, 8, 1797401528421415455153887561665167144537155215168659720⟩,
  ⟨181, 162, 8, 1248613468729825846373099453609319224995710911156733969⟩,
  ⟨193, 81, 8, 1185098216333361396935629125511706362289743739060453581722⟩,
  ⟨193, 112, 8, 5253999476249732731112787942378375291058394512908539429587⟩,
  ⟨229, 107, 7, 21122172177367031617604625446546316387023477729789432510505182945800⟩]

def l5_4 : List (Nat × Nat) := []

theorem a5_4 : (g5_4).all (G33.approved 5 4 11) = true := by decide +kernel

theorem s5_4_0 : G33.spanB (G33.checked g5_4 l5_4) 0 128 = true := by decide +kernel

theorem s5_4_128 : G33.spanB (G33.checked g5_4 l5_4) 128 128 = true := by decide +kernel

theorem s5_4_256 : G33.spanB (G33.checked g5_4 l5_4) 256 128 = true := by decide +kernel

theorem s5_4_384 : G33.spanB (G33.checked g5_4 l5_4) 384 128 = true := by decide +kernel

theorem s5_4_512 : G33.spanB (G33.checked g5_4 l5_4) 512 128 = true := by decide +kernel

theorem s5_4_640 : G33.spanB (G33.checked g5_4 l5_4) 640 128 = true := by decide +kernel

theorem s5_4_768 : G33.spanB (G33.checked g5_4 l5_4) 768 128 = true := by decide +kernel

theorem s5_4_896 : G33.spanB (G33.checked g5_4 l5_4) 896 128 = true := by decide +kernel

theorem s5_4_1024 : G33.spanB (G33.checked g5_4 l5_4) 1024 128 = true := by decide +kernel

theorem s5_4_1152 : G33.spanB (G33.checked g5_4 l5_4) 1152 128 = true := by decide +kernel

theorem s5_4_1280 : G33.spanB (G33.checked g5_4 l5_4) 1280 128 = true := by decide +kernel

theorem s5_4_1408 : G33.spanB (G33.checked g5_4 l5_4) 1408 128 = true := by decide +kernel

theorem s5_4_1536 : G33.spanB (G33.checked g5_4 l5_4) 1536 128 = true := by decide +kernel

theorem e5_4 : ∀ j, j < 1664 → G33.checked g5_4 l5_4 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s5_4_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s5_4_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s5_4_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s5_4_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s5_4_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s5_4_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s5_4_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s5_4_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s5_4_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s5_4_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s5_4_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s5_4_1408 (by omega) (by omega)
  exact G33.readSpan s5_4_1536 (by omega) (by omega)

theorem shut5_4 : G33.Shut 11 (5, 4) :=
  G33.finish (G33.packCert g5_4 a5_4 e5_4) (by
    intro t ht
    simp [l5_4] at ht)

def g5_5 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 17822688022⟩,
  ⟨37, 31, 10, 86711124⟩,
  ⟨61, 11, 9, 1195726597358092429⟩,
  ⟨61, 50, 9, 226451025463193601⟩,
  ⟨73, 27, 9, 5018602448409779529758⟩,
  ⟨73, 46, 9, 11309735114307971424⟩,
  ⟨97, 22, 9, 50373750854901302928747594337⟩,
  ⟨97, 75, 9, 79385334689752081963403720601⟩,
  ⟨109, 33, 8, 182690666163166435055457536868676⟩,
  ⟨109, 76, 8, 40565666727246365061482986508436⟩,
  ⟨157, 28, 8, 166534147867778590734620356844345576682043343648⟩,
  ⟨157, 129, 8, 47655349778928166326416861975526378351767733298⟩,
  ⟨181, 19, 8, 395657909170431588809173223572044970816381333820147922⟩,
  ⟨181, 162, 8, 957814211727318185185189221841780061153414264943861804⟩,
  ⟨193, 81, 8, 1770640437874449466716920389635380870278100174460868896519⟩,
  ⟨193, 112, 8, 4807869625545983342390723997555647839594174782314836394547⟩,
  ⟨229, 107, 7, 669054755135336140735517955774995261928036981561231501626870528885032⟩,
  ⟨229, 122, 7, 11924099482323796649412832962031656218167631465014787030182060393504⟩]

def l5_5 : List (Nat × Nat) := []

theorem a5_5 : (g5_5).all (G33.approved 5 5 11) = true := by decide +kernel

theorem s5_5_0 : G33.spanB (G33.checked g5_5 l5_5) 0 128 = true := by decide +kernel

theorem s5_5_128 : G33.spanB (G33.checked g5_5 l5_5) 128 128 = true := by decide +kernel

theorem s5_5_256 : G33.spanB (G33.checked g5_5 l5_5) 256 128 = true := by decide +kernel

theorem s5_5_384 : G33.spanB (G33.checked g5_5 l5_5) 384 128 = true := by decide +kernel

theorem s5_5_512 : G33.spanB (G33.checked g5_5 l5_5) 512 128 = true := by decide +kernel

theorem s5_5_640 : G33.spanB (G33.checked g5_5 l5_5) 640 128 = true := by decide +kernel

theorem s5_5_768 : G33.spanB (G33.checked g5_5 l5_5) 768 128 = true := by decide +kernel

theorem s5_5_896 : G33.spanB (G33.checked g5_5 l5_5) 896 128 = true := by decide +kernel

theorem s5_5_1024 : G33.spanB (G33.checked g5_5 l5_5) 1024 128 = true := by decide +kernel

theorem s5_5_1152 : G33.spanB (G33.checked g5_5 l5_5) 1152 128 = true := by decide +kernel

theorem s5_5_1280 : G33.spanB (G33.checked g5_5 l5_5) 1280 128 = true := by decide +kernel

theorem s5_5_1408 : G33.spanB (G33.checked g5_5 l5_5) 1408 128 = true := by decide +kernel

theorem s5_5_1536 : G33.spanB (G33.checked g5_5 l5_5) 1536 128 = true := by decide +kernel

theorem e5_5 : ∀ j, j < 1664 → G33.checked g5_5 l5_5 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s5_5_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s5_5_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s5_5_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s5_5_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s5_5_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s5_5_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s5_5_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s5_5_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s5_5_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s5_5_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s5_5_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s5_5_1408 (by omega) (by omega)
  exact G33.readSpan s5_5_1536 (by omega) (by omega)

theorem shut5_5 : G33.Shut 11 (5, 5) :=
  G33.finish (G33.packCert g5_5 a5_5 e5_5) (by
    intro t ht
    simp [l5_5] at ht)

def g6_0 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 40863007037⟩,
  ⟨37, 31, 10, 40863007037⟩,
  ⟨61, 11, 9, 72058043671751936⟩,
  ⟨61, 50, 9, 72058043671751936⟩,
  ⟨73, 27, 9, 8860788656999711883298⟩,
  ⟨73, 46, 9, 8860788656999711883298⟩,
  ⟨97, 22, 9, 22903857121004596615316605584⟩,
  ⟨97, 75, 9, 22903857121004596615316605584⟩,
  ⟨109, 33, 8, 297267572869758349733689570311794⟩,
  ⟨109, 76, 8, 297267572869758349733689570311794⟩,
  ⟨157, 28, 8, 86353536751783019907322077148383065491361517616⟩,
  ⟨157, 129, 8, 86353536751783019907322077148383065491361517616⟩,
  ⟨181, 19, 8, 2881551553454205597513931913110331792572468116584430745⟩,
  ⟨181, 162, 8, 2881551553454205597513931913110331792572468116584430745⟩,
  ⟨193, 81, 8, 1002301545606145455651693132417735695869604662917448664642⟩,
  ⟨193, 112, 8, 1002301545606145455651693132417735695869604662917448664642⟩,
  ⟨229, 107, 7, 513935556828248121572080807362211181417268082217658334435038890038170⟩,
  ⟨229, 122, 7, 513935556828248121572080807362211181417268082217658334435038890038170⟩,
  ⟨241, 64, 7, 2655500836720158052969752674414977595887057262238689278353071558334877833⟩,
  ⟨241, 177, 7, 2655500836720158052969752674414977595887057262238689278353071558334877833⟩,
  ⟨277, 60, 7, 72230208686886980624221381289905673306949125449009472460814893370768040636839133516⟩]

def l6_0 : List (Nat × Nat) := []

theorem a6_0 : (g6_0).all (G33.approved 6 0 11) = true := by decide +kernel

theorem s6_0_0 : G33.spanB (G33.checked g6_0 l6_0) 0 128 = true := by decide +kernel

theorem s6_0_128 : G33.spanB (G33.checked g6_0 l6_0) 128 128 = true := by decide +kernel

theorem s6_0_256 : G33.spanB (G33.checked g6_0 l6_0) 256 128 = true := by decide +kernel

theorem s6_0_384 : G33.spanB (G33.checked g6_0 l6_0) 384 128 = true := by decide +kernel

theorem s6_0_512 : G33.spanB (G33.checked g6_0 l6_0) 512 128 = true := by decide +kernel

theorem s6_0_640 : G33.spanB (G33.checked g6_0 l6_0) 640 128 = true := by decide +kernel

theorem s6_0_768 : G33.spanB (G33.checked g6_0 l6_0) 768 128 = true := by decide +kernel

theorem s6_0_896 : G33.spanB (G33.checked g6_0 l6_0) 896 128 = true := by decide +kernel

theorem s6_0_1024 : G33.spanB (G33.checked g6_0 l6_0) 1024 128 = true := by decide +kernel

theorem s6_0_1152 : G33.spanB (G33.checked g6_0 l6_0) 1152 128 = true := by decide +kernel

theorem s6_0_1280 : G33.spanB (G33.checked g6_0 l6_0) 1280 128 = true := by decide +kernel

theorem s6_0_1408 : G33.spanB (G33.checked g6_0 l6_0) 1408 128 = true := by decide +kernel

theorem s6_0_1536 : G33.spanB (G33.checked g6_0 l6_0) 1536 128 = true := by decide +kernel

theorem e6_0 : ∀ j, j < 1664 → G33.checked g6_0 l6_0 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s6_0_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s6_0_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s6_0_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s6_0_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s6_0_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s6_0_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s6_0_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s6_0_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s6_0_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s6_0_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s6_0_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s6_0_1408 (by omega) (by omega)
  exact G33.readSpan s6_0_1536 (by omega) (by omega)

theorem shut6_0 : G33.Shut 11 (6, 0) :=
  G33.finish (G33.packCert g6_0 a6_0 e6_0) (by
    intro t ht
    simp [l6_0] at ht)

end QEG
