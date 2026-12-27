import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 15+2i, 15+3i, 15+4i, 15+5i, 15+6i, 15+7i, 15+8i, 15+9i, 15+10i, 15+11i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g15_2 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 43420090939⟩,
  ⟨37, 31, 10, 109003164194⟩,
  ⟨61, 11, 9, 541141263267657367⟩,
  ⟨61, 50, 9, 604617091728933952⟩,
  ⟨73, 27, 9, 1721965954347017982722⟩,
  ⟨73, 46, 9, 667438373662504325570⟩,
  ⟨97, 22, 9, 61987166462953948351398789252⟩,
  ⟨97, 75, 9, 2561500789462583126999014944⟩,
  ⟨109, 33, 8, 324803369488570788625938003758084⟩,
  ⟨109, 76, 8, 40565666727246365061482986508436⟩,
  ⟨157, 28, 8, 1918077983876370129255814423168032728368162384⟩,
  ⟨157, 129, 8, 39305602431808642509169142266548412942443961377⟩,
  ⟨181, 19, 8, 287343105163550515818892071806274020466577516697772200⟩,
  ⟨181, 162, 8, 2299601510564849980866044387065095914383901652105921026⟩,
  ⟨193, 81, 8, 9430978449688017110234309945086572005476715328904700670546⟩,
  ⟨193, 112, 8, 3171029599364211455925636287838190543881065865899712512250⟩]

def l15_2 : List (Nat × Nat) := []

theorem a15_2 : (g15_2).all (G33.approved 15 2 11) = true := by decide +kernel

theorem s15_2_0 : G33.spanB (G33.checked g15_2 l15_2) 0 128 = true := by decide +kernel

theorem s15_2_128 : G33.spanB (G33.checked g15_2 l15_2) 128 128 = true := by decide +kernel

theorem s15_2_256 : G33.spanB (G33.checked g15_2 l15_2) 256 128 = true := by decide +kernel

theorem s15_2_384 : G33.spanB (G33.checked g15_2 l15_2) 384 128 = true := by decide +kernel

theorem s15_2_512 : G33.spanB (G33.checked g15_2 l15_2) 512 128 = true := by decide +kernel

theorem s15_2_640 : G33.spanB (G33.checked g15_2 l15_2) 640 128 = true := by decide +kernel

theorem s15_2_768 : G33.spanB (G33.checked g15_2 l15_2) 768 128 = true := by decide +kernel

theorem s15_2_896 : G33.spanB (G33.checked g15_2 l15_2) 896 128 = true := by decide +kernel

theorem s15_2_1024 : G33.spanB (G33.checked g15_2 l15_2) 1024 128 = true := by decide +kernel

theorem s15_2_1152 : G33.spanB (G33.checked g15_2 l15_2) 1152 128 = true := by decide +kernel

theorem s15_2_1280 : G33.spanB (G33.checked g15_2 l15_2) 1280 128 = true := by decide +kernel

theorem s15_2_1408 : G33.spanB (G33.checked g15_2 l15_2) 1408 128 = true := by decide +kernel

theorem s15_2_1536 : G33.spanB (G33.checked g15_2 l15_2) 1536 128 = true := by decide +kernel

theorem e15_2 : ∀ j, j < 1664 → G33.checked g15_2 l15_2 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s15_2_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s15_2_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s15_2_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s15_2_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s15_2_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s15_2_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s15_2_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s15_2_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s15_2_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s15_2_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s15_2_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s15_2_1408 (by omega) (by omega)
  exact G33.readSpan s15_2_1536 (by omega) (by omega)

theorem shut15_2 : G33.Shut 11 (15, 2) :=
  G33.finish (G33.packCert g15_2 a15_2 e15_2) (by
    intro t ht
    simp [l15_2] at ht)

def g15_3 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 51666259040⟩,
  ⟨37, 31, 10, 73358778790⟩,
  ⟨61, 11, 9, 217268926794037552⟩,
  ⟨61, 50, 9, 1603271122103063098⟩,
  ⟨73, 27, 9, 1939225320601191276686⟩,
  ⟨73, 46, 9, 1372442859284095565859⟩,
  ⟨97, 22, 9, 28359098631189663360118506112⟩,
  ⟨97, 75, 9, 60780976050897307662650967095⟩,
  ⟨109, 33, 8, 53727217064463888612655575110916⟩,
  ⟨109, 76, 8, 387911963258610264923788470651458⟩,
  ⟨157, 28, 8, 37471040548731986876418391138911669952079201009⟩,
  ⟨157, 129, 8, 1918005709018500718521825308562672352757862912⟩,
  ⟨181, 19, 8, 1031188104424605914750171306643681575751911148504526094⟩,
  ⟨181, 162, 8, 188842700046689311123038176198453683974014080605656389⟩,
  ⟨193, 81, 8, 2699695442804913343851611058115267564247223513164231115400⟩,
  ⟨193, 112, 8, 6880306351445335633489567732097115571545829696893231436819⟩,
  ⟨229, 107, 7, 603665562046586865287323198538104000606351178128883772502299194168747⟩,
  ⟨229, 122, 7, 17205476697099854417294886084265030377448574087196699254099662237986⟩,
  ⟨241, 64, 7, 1619522362192401695381121064706654841019779238431729951717964487787808⟩]

def l15_3 : List (Nat × Nat) := []

theorem a15_3 : (g15_3).all (G33.approved 15 3 11) = true := by decide +kernel

theorem s15_3_0 : G33.spanB (G33.checked g15_3 l15_3) 0 128 = true := by decide +kernel

theorem s15_3_128 : G33.spanB (G33.checked g15_3 l15_3) 128 128 = true := by decide +kernel

theorem s15_3_256 : G33.spanB (G33.checked g15_3 l15_3) 256 128 = true := by decide +kernel

theorem s15_3_384 : G33.spanB (G33.checked g15_3 l15_3) 384 128 = true := by decide +kernel

theorem s15_3_512 : G33.spanB (G33.checked g15_3 l15_3) 512 128 = true := by decide +kernel

theorem s15_3_640 : G33.spanB (G33.checked g15_3 l15_3) 640 128 = true := by decide +kernel

theorem s15_3_768 : G33.spanB (G33.checked g15_3 l15_3) 768 128 = true := by decide +kernel

theorem s15_3_896 : G33.spanB (G33.checked g15_3 l15_3) 896 128 = true := by decide +kernel

theorem s15_3_1024 : G33.spanB (G33.checked g15_3 l15_3) 1024 128 = true := by decide +kernel

theorem s15_3_1152 : G33.spanB (G33.checked g15_3 l15_3) 1152 128 = true := by decide +kernel

theorem s15_3_1280 : G33.spanB (G33.checked g15_3 l15_3) 1280 128 = true := by decide +kernel

theorem s15_3_1408 : G33.spanB (G33.checked g15_3 l15_3) 1408 128 = true := by decide +kernel

theorem s15_3_1536 : G33.spanB (G33.checked g15_3 l15_3) 1536 128 = true := by decide +kernel

theorem e15_3 : ∀ j, j < 1664 → G33.checked g15_3 l15_3 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s15_3_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s15_3_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s15_3_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s15_3_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s15_3_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s15_3_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s15_3_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s15_3_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s15_3_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s15_3_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s15_3_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s15_3_1408 (by omega) (by omega)
  exact G33.readSpan s15_3_1536 (by omega) (by omega)

theorem shut15_3 : G33.Shut 11 (15, 3) :=
  G33.finish (G33.packCert g15_3 a15_3 e15_3) (by
    intro t ht
    simp [l15_3] at ht)

def g15_4 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 112495597832⟩,
  ⟨37, 31, 10, 92646592514⟩,
  ⟨61, 11, 9, 1762044358076399688⟩,
  ⟨61, 50, 9, 1063567616133453526⟩,
  ⟨73, 27, 9, 8339802586311690293848⟩,
  ⟨73, 46, 9, 907479021627943821580⟩,
  ⟨97, 22, 9, 22903857121004596615316605584⟩,
  ⟨97, 75, 9, 4048090183411913345354361820⟩,
  ⟨109, 33, 8, 11558696226195661618262321561913⟩,
  ⟨109, 76, 8, 155099816367266060234367385600265⟩,
  ⟨157, 28, 8, 26987653197822706207176200676993631601267531952⟩,
  ⟨157, 129, 8, 158800645465641717055162248972309573468575369860⟩,
  ⟨181, 19, 8, 957814211727318185185189221841780061153414264943861804⟩,
  ⟨181, 162, 8, 2305060107113667266099062386305788129014613343850516608⟩,
  ⟨193, 81, 8, 2499047138420535103958519616552729109809136961446730796280⟩,
  ⟨193, 112, 8, 1037627094374281382588857057801224379815805964908916969098⟩]

def l15_4 : List (Nat × Nat) := []

theorem a15_4 : (g15_4).all (G33.approved 15 4 11) = true := by decide +kernel

theorem s15_4_0 : G33.spanB (G33.checked g15_4 l15_4) 0 128 = true := by decide +kernel

theorem s15_4_128 : G33.spanB (G33.checked g15_4 l15_4) 128 128 = true := by decide +kernel

theorem s15_4_256 : G33.spanB (G33.checked g15_4 l15_4) 256 128 = true := by decide +kernel

theorem s15_4_384 : G33.spanB (G33.checked g15_4 l15_4) 384 128 = true := by decide +kernel

theorem s15_4_512 : G33.spanB (G33.checked g15_4 l15_4) 512 128 = true := by decide +kernel

theorem s15_4_640 : G33.spanB (G33.checked g15_4 l15_4) 640 128 = true := by decide +kernel

theorem s15_4_768 : G33.spanB (G33.checked g15_4 l15_4) 768 128 = true := by decide +kernel

theorem s15_4_896 : G33.spanB (G33.checked g15_4 l15_4) 896 128 = true := by decide +kernel

theorem s15_4_1024 : G33.spanB (G33.checked g15_4 l15_4) 1024 128 = true := by decide +kernel

theorem s15_4_1152 : G33.spanB (G33.checked g15_4 l15_4) 1152 128 = true := by decide +kernel

theorem s15_4_1280 : G33.spanB (G33.checked g15_4 l15_4) 1280 128 = true := by decide +kernel

theorem s15_4_1408 : G33.spanB (G33.checked g15_4 l15_4) 1408 128 = true := by decide +kernel

theorem s15_4_1536 : G33.spanB (G33.checked g15_4 l15_4) 1536 128 = true := by decide +kernel

theorem e15_4 : ∀ j, j < 1664 → G33.checked g15_4 l15_4 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s15_4_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s15_4_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s15_4_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s15_4_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s15_4_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s15_4_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s15_4_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s15_4_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s15_4_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s15_4_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s15_4_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s15_4_1408 (by omega) (by omega)
  exact G33.readSpan s15_4_1536 (by omega) (by omega)

theorem shut15_4 : G33.Shut 11 (15, 4) :=
  G33.finish (G33.packCert g15_4 a15_4 e15_4) (by
    intro t ht
    simp [l15_4] at ht)

def g15_5 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 6189514833⟩,
  ⟨37, 31, 10, 9742504996⟩,
  ⟨61, 11, 9, 1000934938590421703⟩,
  ⟨61, 50, 9, 1790210581310342348⟩,
  ⟨73, 27, 9, 4780626548345253554920⟩,
  ⟨73, 46, 9, 7683623140011668966528⟩,
  ⟨97, 22, 9, 99170617689733078878650162567⟩,
  ⟨97, 75, 9, 81817274408584801207200017408⟩,
  ⟨109, 33, 8, 144536968535114454138942629995073⟩,
  ⟨109, 76, 8, 81290585001997024088047758150985⟩,
  ⟨157, 28, 8, 35878066275309242984075811041163973697554908271⟩,
  ⟨157, 129, 8, 18844130049329796208924371711686891894447933675⟩,
  ⟨181, 19, 8, 1248613468729825846373099453609319224995710911156733969⟩,
  ⟨181, 162, 8, 1538727328649916669656289674608527339459437117544110112⟩,
  ⟨193, 81, 8, 7261733682842092321758120642296596182007519362013271720314⟩,
  ⟨193, 112, 8, 6674145292680743567220549664748869080793366556001518840086⟩,
  ⟨229, 107, 7, 460755409478612523862005381462972738795355775919777998678228289847300⟩,
  ⟨229, 122, 7, 547842017242601622325865660540999152068922918111747105829007284144234⟩,
  ⟨241, 64, 7, 2710717851785165074697308531837469262186689128957721349810754026924631168⟩,
  ⟨241, 177, 7, 249433704873753068389613698364032926310968767277900091991650401084312641⟩]

def l15_5 : List (Nat × Nat) := []

theorem a15_5 : (g15_5).all (G33.approved 15 5 11) = true := by decide +kernel

theorem s15_5_0 : G33.spanB (G33.checked g15_5 l15_5) 0 128 = true := by decide +kernel

theorem s15_5_128 : G33.spanB (G33.checked g15_5 l15_5) 128 128 = true := by decide +kernel

theorem s15_5_256 : G33.spanB (G33.checked g15_5 l15_5) 256 128 = true := by decide +kernel

theorem s15_5_384 : G33.spanB (G33.checked g15_5 l15_5) 384 128 = true := by decide +kernel

theorem s15_5_512 : G33.spanB (G33.checked g15_5 l15_5) 512 128 = true := by decide +kernel

theorem s15_5_640 : G33.spanB (G33.checked g15_5 l15_5) 640 128 = true := by decide +kernel

theorem s15_5_768 : G33.spanB (G33.checked g15_5 l15_5) 768 128 = true := by decide +kernel

theorem s15_5_896 : G33.spanB (G33.checked g15_5 l15_5) 896 128 = true := by decide +kernel

theorem s15_5_1024 : G33.spanB (G33.checked g15_5 l15_5) 1024 128 = true := by decide +kernel

theorem s15_5_1152 : G33.spanB (G33.checked g15_5 l15_5) 1152 128 = true := by decide +kernel

theorem s15_5_1280 : G33.spanB (G33.checked g15_5 l15_5) 1280 128 = true := by decide +kernel

theorem s15_5_1408 : G33.spanB (G33.checked g15_5 l15_5) 1408 128 = true := by decide +kernel

theorem s15_5_1536 : G33.spanB (G33.checked g15_5 l15_5) 1536 128 = true := by decide +kernel

theorem e15_5 : ∀ j, j < 1664 → G33.checked g15_5 l15_5 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s15_5_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s15_5_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s15_5_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s15_5_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s15_5_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s15_5_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s15_5_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s15_5_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s15_5_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s15_5_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s15_5_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s15_5_1408 (by omega) (by omega)
  exact G33.readSpan s15_5_1536 (by omega) (by omega)

theorem shut15_5 : G33.Shut 11 (15, 5) :=
  G33.finish (G33.packCert g15_5 a15_5 e15_5) (by
    intro t ht
    simp [l15_5] at ht)

def g15_6 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 19891106433⟩,
  ⟨37, 31, 10, 40139601664⟩,
  ⟨61, 11, 9, 669374406688763217⟩,
  ⟨61, 50, 9, 594483983952249920⟩,
  ⟨73, 27, 9, 1921965336199653982274⟩,
  ⟨73, 46, 9, 5368146953049295984401⟩,
  ⟨97, 22, 9, 45187490644878707223118759939⟩,
  ⟨97, 75, 9, 15233665989302943319289233425⟩,
  ⟨109, 33, 8, 165609965215303046218118834755920⟩,
  ⟨109, 76, 8, 96351449870478498583225934587464⟩,
  ⟨157, 28, 8, 44075218538486492831127608421144692735441373060⟩,
  ⟨157, 129, 8, 715585660375764471200303730591360885969651361⟩,
  ⟨181, 19, 8, 2895015815181179545172378364644196132035365170318341208⟩,
  ⟨181, 162, 8, 1934000914882118693097998265347398407798225989670277205⟩,
  ⟨193, 81, 8, 6832647878849133666969383099724143535726181598607845426978⟩,
  ⟨193, 112, 8, 1232180427019142599926752727194498273762498456306379444608⟩]

def l15_6 : List (Nat × Nat) := []

theorem a15_6 : (g15_6).all (G33.approved 15 6 11) = true := by decide +kernel

theorem s15_6_0 : G33.spanB (G33.checked g15_6 l15_6) 0 128 = true := by decide +kernel

theorem s15_6_128 : G33.spanB (G33.checked g15_6 l15_6) 128 128 = true := by decide +kernel

theorem s15_6_256 : G33.spanB (G33.checked g15_6 l15_6) 256 128 = true := by decide +kernel

theorem s15_6_384 : G33.spanB (G33.checked g15_6 l15_6) 384 128 = true := by decide +kernel

theorem s15_6_512 : G33.spanB (G33.checked g15_6 l15_6) 512 128 = true := by decide +kernel

theorem s15_6_640 : G33.spanB (G33.checked g15_6 l15_6) 640 128 = true := by decide +kernel

theorem s15_6_768 : G33.spanB (G33.checked g15_6 l15_6) 768 128 = true := by decide +kernel

theorem s15_6_896 : G33.spanB (G33.checked g15_6 l15_6) 896 128 = true := by decide +kernel

theorem s15_6_1024 : G33.spanB (G33.checked g15_6 l15_6) 1024 128 = true := by decide +kernel

theorem s15_6_1152 : G33.spanB (G33.checked g15_6 l15_6) 1152 128 = true := by decide +kernel

theorem s15_6_1280 : G33.spanB (G33.checked g15_6 l15_6) 1280 128 = true := by decide +kernel

theorem s15_6_1408 : G33.spanB (G33.checked g15_6 l15_6) 1408 128 = true := by decide +kernel

theorem s15_6_1536 : G33.spanB (G33.checked g15_6 l15_6) 1536 128 = true := by decide +kernel

theorem e15_6 : ∀ j, j < 1664 → G33.checked g15_6 l15_6 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s15_6_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s15_6_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s15_6_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s15_6_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s15_6_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s15_6_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s15_6_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s15_6_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s15_6_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s15_6_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s15_6_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s15_6_1408 (by omega) (by omega)
  exact G33.readSpan s15_6_1536 (by omega) (by omega)

theorem shut15_6 : G33.Shut 11 (15, 6) :=
  G33.finish (G33.packCert g15_6 a15_6 e15_6) (by
    intro t ht
    simp [l15_6] at ht)

def g15_7 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 123621212740⟩,
  ⟨37, 31, 10, 99053997589⟩,
  ⟨61, 11, 9, 1160259719500677144⟩,
  ⟨61, 50, 9, 1195726597358092429⟩,
  ⟨73, 27, 9, 2808880319038849756872⟩,
  ⟨73, 46, 9, 3394617775697303962242⟩,
  ⟨97, 22, 9, 22418490548846215025273080376⟩,
  ⟨97, 75, 9, 2359979832649184347942887687⟩,
  ⟨109, 33, 8, 163247189732901579739091899412482⟩,
  ⟨109, 76, 8, 88990250625258916038749604761621⟩,
  ⟨157, 28, 8, 13708339211575646836353676147853172734421665823⟩,
  ⟨157, 129, 8, 105508707492464279575094680499621129011051749446⟩,
  ⟨181, 19, 8, 682916611129769319596486826499229154234765346908709082⟩,
  ⟨181, 162, 8, 100605586157071638185616472155404489214421919334400⟩,
  ⟨193, 81, 8, 1925937394173726483720256809021443214458253014349284901025⟩,
  ⟨193, 112, 8, 3200642567499071051159648242524581474345761425140964926597⟩,
  ⟨229, 107, 7, 462065966806327740853587097192573058232719082884900669793162653446464⟩,
  ⟨229, 122, 7, 14336153608325984597537103450524413296481797427723987070121943529654⟩]

def l15_7 : List (Nat × Nat) := []

theorem a15_7 : (g15_7).all (G33.approved 15 7 11) = true := by decide +kernel

theorem s15_7_0 : G33.spanB (G33.checked g15_7 l15_7) 0 128 = true := by decide +kernel

theorem s15_7_128 : G33.spanB (G33.checked g15_7 l15_7) 128 128 = true := by decide +kernel

theorem s15_7_256 : G33.spanB (G33.checked g15_7 l15_7) 256 128 = true := by decide +kernel

theorem s15_7_384 : G33.spanB (G33.checked g15_7 l15_7) 384 128 = true := by decide +kernel

theorem s15_7_512 : G33.spanB (G33.checked g15_7 l15_7) 512 128 = true := by decide +kernel

theorem s15_7_640 : G33.spanB (G33.checked g15_7 l15_7) 640 128 = true := by decide +kernel

theorem s15_7_768 : G33.spanB (G33.checked g15_7 l15_7) 768 128 = true := by decide +kernel

theorem s15_7_896 : G33.spanB (G33.checked g15_7 l15_7) 896 128 = true := by decide +kernel

theorem s15_7_1024 : G33.spanB (G33.checked g15_7 l15_7) 1024 128 = true := by decide +kernel

theorem s15_7_1152 : G33.spanB (G33.checked g15_7 l15_7) 1152 128 = true := by decide +kernel

theorem s15_7_1280 : G33.spanB (G33.checked g15_7 l15_7) 1280 128 = true := by decide +kernel

theorem s15_7_1408 : G33.spanB (G33.checked g15_7 l15_7) 1408 128 = true := by decide +kernel

theorem s15_7_1536 : G33.spanB (G33.checked g15_7 l15_7) 1536 128 = true := by decide +kernel

theorem e15_7 : ∀ j, j < 1664 → G33.checked g15_7 l15_7 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s15_7_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s15_7_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s15_7_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s15_7_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s15_7_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s15_7_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s15_7_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s15_7_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s15_7_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s15_7_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s15_7_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s15_7_1408 (by omega) (by omega)
  exact G33.readSpan s15_7_1536 (by omega) (by omega)

theorem shut15_7 : G33.Shut 11 (15, 7) :=
  G33.finish (G33.packCert g15_7 a15_7 e15_7) (by
    intro t ht
    simp [l15_7] at ht)

def g15_8 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 90415661193⟩,
  ⟨37, 31, 10, 6648789004⟩,
  ⟨61, 11, 9, 1312208762290969896⟩,
  ⟨61, 50, 9, 216317917686509568⟩,
  ⟨73, 27, 9, 609089407597419709724⟩,
  ⟨73, 46, 9, 4429236336294633690828⟩,
  ⟨97, 22, 9, 1245755740652270699663333040⟩,
  ⟨97, 75, 9, 61976545553843485344011956227⟩,
  ⟨109, 33, 8, 182690666163166435055457536868676⟩,
  ⟨109, 76, 8, 507863664736394783188921520016944⟩,
  ⟨157, 28, 8, 119889373393730603455691822239548194457439469733⟩,
  ⟨157, 129, 8, 161828368952207117777248865154734591293585371138⟩,
  ⟨181, 19, 8, 12092844741756913115213456356567457679268430352534754⟩,
  ⟨181, 162, 8, 247933682855075169183889267918197221838970172706763564⟩,
  ⟨193, 81, 8, 1889712616071394938121755784916347566676028445424447652644⟩,
  ⟨193, 112, 8, 10038810034455471119810079875965810777545487795758385262932⟩,
  ⟨229, 107, 7, 27539534749609374829065986241057400791554317796869400558000811036960⟩]

def l15_8 : List (Nat × Nat) := []

theorem a15_8 : (g15_8).all (G33.approved 15 8 11) = true := by decide +kernel

theorem s15_8_0 : G33.spanB (G33.checked g15_8 l15_8) 0 128 = true := by decide +kernel

theorem s15_8_128 : G33.spanB (G33.checked g15_8 l15_8) 128 128 = true := by decide +kernel

theorem s15_8_256 : G33.spanB (G33.checked g15_8 l15_8) 256 128 = true := by decide +kernel

theorem s15_8_384 : G33.spanB (G33.checked g15_8 l15_8) 384 128 = true := by decide +kernel

theorem s15_8_512 : G33.spanB (G33.checked g15_8 l15_8) 512 128 = true := by decide +kernel

theorem s15_8_640 : G33.spanB (G33.checked g15_8 l15_8) 640 128 = true := by decide +kernel

theorem s15_8_768 : G33.spanB (G33.checked g15_8 l15_8) 768 128 = true := by decide +kernel

theorem s15_8_896 : G33.spanB (G33.checked g15_8 l15_8) 896 128 = true := by decide +kernel

theorem s15_8_1024 : G33.spanB (G33.checked g15_8 l15_8) 1024 128 = true := by decide +kernel

theorem s15_8_1152 : G33.spanB (G33.checked g15_8 l15_8) 1152 128 = true := by decide +kernel

theorem s15_8_1280 : G33.spanB (G33.checked g15_8 l15_8) 1280 128 = true := by decide +kernel

theorem s15_8_1408 : G33.spanB (G33.checked g15_8 l15_8) 1408 128 = true := by decide +kernel

theorem s15_8_1536 : G33.spanB (G33.checked g15_8 l15_8) 1536 128 = true := by decide +kernel

theorem e15_8 : ∀ j, j < 1664 → G33.checked g15_8 l15_8 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s15_8_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s15_8_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s15_8_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s15_8_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s15_8_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s15_8_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s15_8_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s15_8_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s15_8_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s15_8_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s15_8_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s15_8_1408 (by omega) (by omega)
  exact G33.readSpan s15_8_1536 (by omega) (by omega)

theorem shut15_8 : G33.Shut 11 (15, 8) :=
  G33.finish (G33.packCert g15_8 a15_8 e15_8) (by
    intro t ht
    simp [l15_8] at ht)

def g15_9 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 77319957208⟩,
  ⟨37, 31, 10, 17822688022⟩,
  ⟨61, 11, 9, 1193457612507842957⟩,
  ⟨61, 50, 9, 1276035479590248621⟩,
  ⟨73, 27, 9, 4983071160895038410896⟩,
  ⟨73, 46, 9, 5522498513125297529319⟩,
  ⟨97, 22, 9, 7583064110334916469439283667⟩,
  ⟨97, 75, 9, 154123879919147898556244495052⟩,
  ⟨109, 33, 8, 46933154005087037193667078863360⟩,
  ⟨109, 76, 8, 346708517641909149893976400610825⟩,
  ⟨157, 28, 8, 120637292643061621030984932017296727439257152096⟩,
  ⟨157, 129, 8, 54336119923456775618721436165909693437307404390⟩,
  ⟨181, 19, 8, 48662501067352160436090355212018296692052883270864641⟩,
  ⟨181, 162, 8, 1294394507526691082372975998181775337795730309643044631⟩,
  ⟨193, 81, 8, 296386081035412344909184935864035571621544139273053495842⟩,
  ⟨193, 112, 8, 7895515830508997807818709571966378424963373891595595844416⟩,
  ⟨229, 107, 7, 580096510555541393949496733964895051364352704517047559318204113359498⟩,
  ⟨229, 122, 7, 1007491637152092479233686984895699265356038786862221683178321621029⟩]

def l15_9 : List (Nat × Nat) := []

theorem a15_9 : (g15_9).all (G33.approved 15 9 11) = true := by decide +kernel

theorem s15_9_0 : G33.spanB (G33.checked g15_9 l15_9) 0 128 = true := by decide +kernel

theorem s15_9_128 : G33.spanB (G33.checked g15_9 l15_9) 128 128 = true := by decide +kernel

theorem s15_9_256 : G33.spanB (G33.checked g15_9 l15_9) 256 128 = true := by decide +kernel

theorem s15_9_384 : G33.spanB (G33.checked g15_9 l15_9) 384 128 = true := by decide +kernel

theorem s15_9_512 : G33.spanB (G33.checked g15_9 l15_9) 512 128 = true := by decide +kernel

theorem s15_9_640 : G33.spanB (G33.checked g15_9 l15_9) 640 128 = true := by decide +kernel

theorem s15_9_768 : G33.spanB (G33.checked g15_9 l15_9) 768 128 = true := by decide +kernel

theorem s15_9_896 : G33.spanB (G33.checked g15_9 l15_9) 896 128 = true := by decide +kernel

theorem s15_9_1024 : G33.spanB (G33.checked g15_9 l15_9) 1024 128 = true := by decide +kernel

theorem s15_9_1152 : G33.spanB (G33.checked g15_9 l15_9) 1152 128 = true := by decide +kernel

theorem s15_9_1280 : G33.spanB (G33.checked g15_9 l15_9) 1280 128 = true := by decide +kernel

theorem s15_9_1408 : G33.spanB (G33.checked g15_9 l15_9) 1408 128 = true := by decide +kernel

theorem s15_9_1536 : G33.spanB (G33.checked g15_9 l15_9) 1536 128 = true := by decide +kernel

theorem e15_9 : ∀ j, j < 1664 → G33.checked g15_9 l15_9 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s15_9_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s15_9_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s15_9_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s15_9_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s15_9_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s15_9_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s15_9_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s15_9_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s15_9_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s15_9_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s15_9_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s15_9_1408 (by omega) (by omega)
  exact G33.readSpan s15_9_1536 (by omega) (by omega)

theorem shut15_9 : G33.Shut 11 (15, 9) :=
  G33.finish (G33.packCert g15_9 a15_9 e15_9) (by
    intro t ht
    simp [l15_9] at ht)

def g15_10 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 9848526983⟩,
  ⟨37, 31, 10, 10742514593⟩,
  ⟨61, 11, 9, 2657387869636897⟩,
  ⟨61, 50, 9, 1239618005210603529⟩,
  ⟨73, 27, 9, 5017531991240971229513⟩,
  ⟨73, 46, 9, 4836514934569817429824⟩,
  ⟨97, 22, 9, 69614881227398585202097788232⟩,
  ⟨97, 75, 9, 63525885665597530656773505342⟩,
  ⟨109, 33, 8, 14619146703561740464892956135684⟩,
  ⟨109, 76, 8, 90325443959182476842817722278800⟩,
  ⟨157, 28, 8, 39452893448190953179229805500480066347646191488⟩,
  ⟨157, 129, 8, 140574293957344065062580285532957594383249622793⟩,
  ⟨181, 19, 8, 289612817228668217978422486522393428274382363141940874⟩,
  ⟨181, 162, 8, 2881551553454205597513931913110331792572468116584430745⟩,
  ⟨193, 81, 8, 2835572833062584309435180868051715023206695026813871403146⟩,
  ⟨193, 112, 8, 6494800004831506968033750453559156985278536602319003425641⟩,
  ⟨229, 107, 7, 95442977972096460423816345561154966124573409849823224735707014273301⟩,
  ⟨229, 122, 7, 493337086307718424152160507653063146912770798086608952696339937190370⟩]

def l15_10 : List (Nat × Nat) := []

theorem a15_10 : (g15_10).all (G33.approved 15 10 11) = true := by decide +kernel

theorem s15_10_0 : G33.spanB (G33.checked g15_10 l15_10) 0 128 = true := by decide +kernel

theorem s15_10_128 : G33.spanB (G33.checked g15_10 l15_10) 128 128 = true := by decide +kernel

theorem s15_10_256 : G33.spanB (G33.checked g15_10 l15_10) 256 128 = true := by decide +kernel

theorem s15_10_384 : G33.spanB (G33.checked g15_10 l15_10) 384 128 = true := by decide +kernel

theorem s15_10_512 : G33.spanB (G33.checked g15_10 l15_10) 512 128 = true := by decide +kernel

theorem s15_10_640 : G33.spanB (G33.checked g15_10 l15_10) 640 128 = true := by decide +kernel

theorem s15_10_768 : G33.spanB (G33.checked g15_10 l15_10) 768 128 = true := by decide +kernel

theorem s15_10_896 : G33.spanB (G33.checked g15_10 l15_10) 896 128 = true := by decide +kernel

theorem s15_10_1024 : G33.spanB (G33.checked g15_10 l15_10) 1024 128 = true := by decide +kernel

theorem s15_10_1152 : G33.spanB (G33.checked g15_10 l15_10) 1152 128 = true := by decide +kernel

theorem s15_10_1280 : G33.spanB (G33.checked g15_10 l15_10) 1280 128 = true := by decide +kernel

theorem s15_10_1408 : G33.spanB (G33.checked g15_10 l15_10) 1408 128 = true := by decide +kernel

theorem s15_10_1536 : G33.spanB (G33.checked g15_10 l15_10) 1536 128 = true := by decide +kernel

theorem e15_10 : ∀ j, j < 1664 → G33.checked g15_10 l15_10 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s15_10_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s15_10_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s15_10_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s15_10_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s15_10_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s15_10_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s15_10_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s15_10_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s15_10_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s15_10_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s15_10_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s15_10_1408 (by omega) (by omega)
  exact G33.readSpan s15_10_1536 (by omega) (by omega)

theorem shut15_10 : G33.Shut 11 (15, 10) :=
  G33.finish (G33.packCert g15_10 a15_10 e15_10) (by
    intro t ht
    simp [l15_10] at ht)

def g15_11 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 13043770690⟩,
  ⟨37, 31, 10, 1393975625⟩,
  ⟨61, 11, 9, 75278037629529392⟩,
  ⟨61, 50, 9, 289180989854859826⟩,
  ⟨73, 27, 9, 3579957647053561934384⟩,
  ⟨73, 46, 9, 7108071833674472001593⟩,
  ⟨97, 22, 9, 19885357562818159289841123689⟩,
  ⟨97, 75, 9, 79291575337552059552771213389⟩,
  ⟨109, 33, 8, 208081685603178895503005664149520⟩,
  ⟨109, 76, 8, 20369549345152198503539020936458⟩,
  ⟨157, 28, 8, 102851521791614191776200667606446033834162332944⟩,
  ⟨157, 129, 8, 11428544632575941582303417037531671619786917362⟩,
  ⟨181, 19, 8, 2318270811853987115747444463242098646214987756261610564⟩,
  ⟨181, 162, 8, 414319820551454278409494391636969083190307394575733300⟩,
  ⟨193, 81, 8, 1572496770836199929777184735059903921371170784895684929614⟩,
  ⟨193, 112, 8, 3139191445568182875794792503400358782743539342811933350283⟩,
  ⟨229, 107, 7, 735452110659466235698224745833457222861635067902602535250732974670912⟩,
  ⟨229, 122, 7, 633619900869492398953923767063397425924922229296801623194271707982401⟩]

def l15_11 : List (Nat × Nat) := []

theorem a15_11 : (g15_11).all (G33.approved 15 11 11) = true := by decide +kernel

theorem s15_11_0 : G33.spanB (G33.checked g15_11 l15_11) 0 128 = true := by decide +kernel

theorem s15_11_128 : G33.spanB (G33.checked g15_11 l15_11) 128 128 = true := by decide +kernel

theorem s15_11_256 : G33.spanB (G33.checked g15_11 l15_11) 256 128 = true := by decide +kernel

theorem s15_11_384 : G33.spanB (G33.checked g15_11 l15_11) 384 128 = true := by decide +kernel

theorem s15_11_512 : G33.spanB (G33.checked g15_11 l15_11) 512 128 = true := by decide +kernel

theorem s15_11_640 : G33.spanB (G33.checked g15_11 l15_11) 640 128 = true := by decide +kernel

theorem s15_11_768 : G33.spanB (G33.checked g15_11 l15_11) 768 128 = true := by decide +kernel

theorem s15_11_896 : G33.spanB (G33.checked g15_11 l15_11) 896 128 = true := by decide +kernel

theorem s15_11_1024 : G33.spanB (G33.checked g15_11 l15_11) 1024 128 = true := by decide +kernel

theorem s15_11_1152 : G33.spanB (G33.checked g15_11 l15_11) 1152 128 = true := by decide +kernel

theorem s15_11_1280 : G33.spanB (G33.checked g15_11 l15_11) 1280 128 = true := by decide +kernel

theorem s15_11_1408 : G33.spanB (G33.checked g15_11 l15_11) 1408 128 = true := by decide +kernel

theorem s15_11_1536 : G33.spanB (G33.checked g15_11 l15_11) 1536 128 = true := by decide +kernel

theorem e15_11 : ∀ j, j < 1664 → G33.checked g15_11 l15_11 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s15_11_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s15_11_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s15_11_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s15_11_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s15_11_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s15_11_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s15_11_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s15_11_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s15_11_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s15_11_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s15_11_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s15_11_1408 (by omega) (by omega)
  exact G33.readSpan s15_11_1536 (by omega) (by omega)

theorem shut15_11 : G33.Shut 11 (15, 11) :=
  G33.finish (G33.packCert g15_11 a15_11 e15_11) (by
    intro t ht
    simp [l15_11] at ht)

end QEG
