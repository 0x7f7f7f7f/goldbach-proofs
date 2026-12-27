import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 31+16i, 31+17i, 31+18i, 31+19i, 31+20i, 31+21i, 32+0i, 32+1i, 32+2i, 32+3i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g31_16 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 40139601664⟩,
  ⟨37, 31, 10, 68766995050⟩,
  ⟨61, 11, 9, 1899391567901773945⟩,
  ⟨61, 50, 9, 1276035479590248621⟩,
  ⟨73, 27, 9, 38066720688013438224⟩,
  ⟨73, 46, 9, 4836514934569817429824⟩,
  ⟨97, 22, 9, 108479940831253760641556534928⟩,
  ⟨97, 75, 9, 82703222778294630267965083657⟩,
  ⟨109, 33, 8, 447813113775751045174121944125826⟩,
  ⟨109, 76, 8, 174959542040213265832536644378660⟩,
  ⟨157, 28, 8, 21199671787134511890660792121362349910261309507⟩,
  ⟨157, 129, 8, 13708339211575646836353676147853172734421665823⟩,
  ⟨181, 19, 8, 160251159916463348385449022725281731833345705632204099⟩,
  ⟨181, 162, 8, 1512036031007378957380625570760439415781803323029073176⟩,
  ⟨193, 81, 8, 9503005234841652925206396039005429293475045920480661450825⟩,
  ⟨193, 112, 8, 537194342145209735184636368959082173073885575612029010436⟩,
  ⟨229, 107, 7, 129749697030043873392006418505513825911323235099478220105931440541706⟩,
  ⟨229, 122, 7, 651149748268955998839176288432577947734950835225742419127159849231266⟩]

def l31_16 : List (Nat × Nat) := []

theorem a31_16 : (g31_16).all (G33.approved 31 16 11) = true := by decide +kernel

theorem s31_16_0 : G33.spanB (G33.checked g31_16 l31_16) 0 128 = true := by decide +kernel

theorem s31_16_128 : G33.spanB (G33.checked g31_16 l31_16) 128 128 = true := by decide +kernel

theorem s31_16_256 : G33.spanB (G33.checked g31_16 l31_16) 256 128 = true := by decide +kernel

theorem s31_16_384 : G33.spanB (G33.checked g31_16 l31_16) 384 128 = true := by decide +kernel

theorem s31_16_512 : G33.spanB (G33.checked g31_16 l31_16) 512 128 = true := by decide +kernel

theorem s31_16_640 : G33.spanB (G33.checked g31_16 l31_16) 640 128 = true := by decide +kernel

theorem s31_16_768 : G33.spanB (G33.checked g31_16 l31_16) 768 128 = true := by decide +kernel

theorem s31_16_896 : G33.spanB (G33.checked g31_16 l31_16) 896 128 = true := by decide +kernel

theorem s31_16_1024 : G33.spanB (G33.checked g31_16 l31_16) 1024 128 = true := by decide +kernel

theorem s31_16_1152 : G33.spanB (G33.checked g31_16 l31_16) 1152 128 = true := by decide +kernel

theorem s31_16_1280 : G33.spanB (G33.checked g31_16 l31_16) 1280 128 = true := by decide +kernel

theorem s31_16_1408 : G33.spanB (G33.checked g31_16 l31_16) 1408 128 = true := by decide +kernel

theorem s31_16_1536 : G33.spanB (G33.checked g31_16 l31_16) 1536 128 = true := by decide +kernel

theorem e31_16 : ∀ j, j < 1664 → G33.checked g31_16 l31_16 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s31_16_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s31_16_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s31_16_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s31_16_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s31_16_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s31_16_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s31_16_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s31_16_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s31_16_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s31_16_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s31_16_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s31_16_1408 (by omega) (by omega)
  exact G33.readSpan s31_16_1536 (by omega) (by omega)

theorem shut31_16 : G33.Shut 11 (31, 16) :=
  G33.finish (G33.packCert g31_16 a31_16 e31_16) (by
    intro t ht
    simp [l31_16] at ht)

def g31_17 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 9742504996⟩,
  ⟨37, 31, 10, 109003164194⟩,
  ⟨61, 11, 9, 2186671777297472330⟩,
  ⟨61, 50, 9, 1239618005210603529⟩,
  ⟨73, 27, 9, 5710465953238689752233⟩,
  ⟨73, 46, 9, 7108071833674472001593⟩,
  ⟨97, 22, 9, 41554334370764415599890547904⟩,
  ⟨97, 75, 9, 124807103836035010787583079379⟩,
  ⟨109, 33, 8, 71052305476728445900742673697280⟩,
  ⟨109, 76, 8, 1836796260603988185217880916624⟩,
  ⟨157, 28, 8, 1438421915385816786854579323326114206690306116⟩,
  ⟨157, 129, 8, 44075218538486492831127608421144692735441373060⟩,
  ⟨181, 19, 8, 1556443889799168400761379222518396904562137038983036931⟩,
  ⟨181, 162, 8, 23945428371062118487277975908315623664705116288845958⟩,
  ⟨193, 81, 8, 8804546169922016683987454925988457904446071700232991844400⟩,
  ⟨193, 112, 8, 3268087421155552635273902008966981111267324150845737844354⟩]

def l31_17 : List (Nat × Nat) := []

theorem a31_17 : (g31_17).all (G33.approved 31 17 11) = true := by decide +kernel

theorem s31_17_0 : G33.spanB (G33.checked g31_17 l31_17) 0 128 = true := by decide +kernel

theorem s31_17_128 : G33.spanB (G33.checked g31_17 l31_17) 128 128 = true := by decide +kernel

theorem s31_17_256 : G33.spanB (G33.checked g31_17 l31_17) 256 128 = true := by decide +kernel

theorem s31_17_384 : G33.spanB (G33.checked g31_17 l31_17) 384 128 = true := by decide +kernel

theorem s31_17_512 : G33.spanB (G33.checked g31_17 l31_17) 512 128 = true := by decide +kernel

theorem s31_17_640 : G33.spanB (G33.checked g31_17 l31_17) 640 128 = true := by decide +kernel

theorem s31_17_768 : G33.spanB (G33.checked g31_17 l31_17) 768 128 = true := by decide +kernel

theorem s31_17_896 : G33.spanB (G33.checked g31_17 l31_17) 896 128 = true := by decide +kernel

theorem s31_17_1024 : G33.spanB (G33.checked g31_17 l31_17) 1024 128 = true := by decide +kernel

theorem s31_17_1152 : G33.spanB (G33.checked g31_17 l31_17) 1152 128 = true := by decide +kernel

theorem s31_17_1280 : G33.spanB (G33.checked g31_17 l31_17) 1280 128 = true := by decide +kernel

theorem s31_17_1408 : G33.spanB (G33.checked g31_17 l31_17) 1408 128 = true := by decide +kernel

theorem s31_17_1536 : G33.spanB (G33.checked g31_17 l31_17) 1536 128 = true := by decide +kernel

theorem e31_17 : ∀ j, j < 1664 → G33.checked g31_17 l31_17 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s31_17_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s31_17_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s31_17_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s31_17_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s31_17_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s31_17_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s31_17_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s31_17_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s31_17_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s31_17_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s31_17_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s31_17_1408 (by omega) (by omega)
  exact G33.readSpan s31_17_1536 (by omega) (by omega)

theorem shut31_17 : G33.Shut 11 (31, 17) :=
  G33.finish (G33.packCert g31_17 a31_17 e31_17) (by
    intro t ht
    simp [l31_17] at ht)

def g31_18 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 92646592514⟩,
  ⟨37, 31, 10, 73358778790⟩,
  ⟨61, 11, 9, 1764877223814909272⟩,
  ⟨61, 50, 9, 289180989854859826⟩,
  ⟨73, 27, 9, 8860788656999711883298⟩,
  ⟨73, 46, 9, 153054368656534031105⟩,
  ⟨97, 22, 9, 80653543111842362554224910376⟩,
  ⟨97, 75, 9, 31014698012442837261041685666⟩,
  ⟨109, 33, 8, 276413441998823216785268488537662⟩,
  ⟨109, 76, 8, 164993530962488505303767445948224⟩,
  ⟨157, 28, 8, 7151518743067414080748117942457207133752035137⟩,
  ⟨157, 129, 8, 35878066275309242984075811041163973697554908271⟩,
  ⟨181, 19, 8, 404044117441105159550142592658573946921276761942905456⟩,
  ⟨181, 162, 8, 3183150622141695949739475565360435169587541700151297⟩,
  ⟨193, 81, 8, 1668696576852378742209238356601309890810645221358058161542⟩,
  ⟨193, 112, 8, 4708465565306330144720990574748698375522480980429436432413⟩,
  ⟨229, 107, 7, 629415332532914402006227834504648439284262341750340936957308324241⟩,
  ⟨229, 122, 7, 500625231650591763971682474600850708138492313443919506964492536561680⟩]

def l31_18 : List (Nat × Nat) := []

theorem a31_18 : (g31_18).all (G33.approved 31 18 11) = true := by decide +kernel

theorem s31_18_0 : G33.spanB (G33.checked g31_18 l31_18) 0 128 = true := by decide +kernel

theorem s31_18_128 : G33.spanB (G33.checked g31_18 l31_18) 128 128 = true := by decide +kernel

theorem s31_18_256 : G33.spanB (G33.checked g31_18 l31_18) 256 128 = true := by decide +kernel

theorem s31_18_384 : G33.spanB (G33.checked g31_18 l31_18) 384 128 = true := by decide +kernel

theorem s31_18_512 : G33.spanB (G33.checked g31_18 l31_18) 512 128 = true := by decide +kernel

theorem s31_18_640 : G33.spanB (G33.checked g31_18 l31_18) 640 128 = true := by decide +kernel

theorem s31_18_768 : G33.spanB (G33.checked g31_18 l31_18) 768 128 = true := by decide +kernel

theorem s31_18_896 : G33.spanB (G33.checked g31_18 l31_18) 896 128 = true := by decide +kernel

theorem s31_18_1024 : G33.spanB (G33.checked g31_18 l31_18) 1024 128 = true := by decide +kernel

theorem s31_18_1152 : G33.spanB (G33.checked g31_18 l31_18) 1152 128 = true := by decide +kernel

theorem s31_18_1280 : G33.spanB (G33.checked g31_18 l31_18) 1280 128 = true := by decide +kernel

theorem s31_18_1408 : G33.spanB (G33.checked g31_18 l31_18) 1408 128 = true := by decide +kernel

theorem s31_18_1536 : G33.spanB (G33.checked g31_18 l31_18) 1536 128 = true := by decide +kernel

theorem e31_18 : ∀ j, j < 1664 → G33.checked g31_18 l31_18 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s31_18_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s31_18_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s31_18_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s31_18_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s31_18_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s31_18_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s31_18_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s31_18_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s31_18_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s31_18_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s31_18_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s31_18_1408 (by omega) (by omega)
  exact G33.readSpan s31_18_1536 (by omega) (by omega)

theorem shut31_18 : G33.Shut 11 (31, 18) :=
  G33.finish (G33.packCert g31_18 a31_18 e31_18) (by
    intro t ht
    simp [l31_18] at ht)

def g31_19 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 73358778790⟩,
  ⟨37, 31, 10, 92646592514⟩,
  ⟨61, 11, 9, 703134456154546388⟩,
  ⟨61, 50, 9, 468520613507764870⟩,
  ⟨73, 27, 9, 355268182360602264800⟩,
  ⟨73, 46, 9, 3551635395061923993860⟩,
  ⟨97, 22, 9, 52167569383636682353371124818⟩,
  ⟨97, 75, 9, 75573892214834200191837556003⟩,
  ⟨109, 33, 8, 204211217647823240795691923567627⟩,
  ⟨109, 76, 8, 40565666727246365061482986508436⟩,
  ⟨157, 28, 8, 91369028157276952060221222706845946505831828481⟩,
  ⟨157, 129, 8, 26987653197822706207176200676993631601267531952⟩,
  ⟨181, 19, 8, 918216956573984823522470680811252805908180459283616547⟩,
  ⟨181, 162, 8, 596807117014708474637159070276292373413537809942409816⟩,
  ⟨193, 81, 8, 5106660620221257237799452669156556293884470431333336933416⟩,
  ⟨193, 112, 8, 4386591195813432583129894793085434089243968672980326679568⟩,
  ⟨229, 107, 7, 14476893883318961303402045863464989215882643572002659028970740733200⟩,
  ⟨229, 122, 7, 118179134981539557608903691904734107556425048625474145611139488304686⟩,
  ⟨241, 64, 7, 1381250497045125196827561828658114780629487111527214323919359291322032130⟩]

def l31_19 : List (Nat × Nat) := []

theorem a31_19 : (g31_19).all (G33.approved 31 19 11) = true := by decide +kernel

theorem s31_19_0 : G33.spanB (G33.checked g31_19 l31_19) 0 128 = true := by decide +kernel

theorem s31_19_128 : G33.spanB (G33.checked g31_19 l31_19) 128 128 = true := by decide +kernel

theorem s31_19_256 : G33.spanB (G33.checked g31_19 l31_19) 256 128 = true := by decide +kernel

theorem s31_19_384 : G33.spanB (G33.checked g31_19 l31_19) 384 128 = true := by decide +kernel

theorem s31_19_512 : G33.spanB (G33.checked g31_19 l31_19) 512 128 = true := by decide +kernel

theorem s31_19_640 : G33.spanB (G33.checked g31_19 l31_19) 640 128 = true := by decide +kernel

theorem s31_19_768 : G33.spanB (G33.checked g31_19 l31_19) 768 128 = true := by decide +kernel

theorem s31_19_896 : G33.spanB (G33.checked g31_19 l31_19) 896 128 = true := by decide +kernel

theorem s31_19_1024 : G33.spanB (G33.checked g31_19 l31_19) 1024 128 = true := by decide +kernel

theorem s31_19_1152 : G33.spanB (G33.checked g31_19 l31_19) 1152 128 = true := by decide +kernel

theorem s31_19_1280 : G33.spanB (G33.checked g31_19 l31_19) 1280 128 = true := by decide +kernel

theorem s31_19_1408 : G33.spanB (G33.checked g31_19 l31_19) 1408 128 = true := by decide +kernel

theorem s31_19_1536 : G33.spanB (G33.checked g31_19 l31_19) 1536 128 = true := by decide +kernel

theorem e31_19 : ∀ j, j < 1664 → G33.checked g31_19 l31_19 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s31_19_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s31_19_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s31_19_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s31_19_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s31_19_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s31_19_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s31_19_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s31_19_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s31_19_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s31_19_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s31_19_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s31_19_1408 (by omega) (by omega)
  exact G33.readSpan s31_19_1536 (by omega) (by omega)

theorem shut31_19 : G33.Shut 11 (31, 19) :=
  G33.finish (G33.packCert g31_19 a31_19 e31_19) (by
    intro t ht
    simp [l31_19] at ht)

def g31_20 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 109003164194⟩,
  ⟨37, 31, 10, 9742504996⟩,
  ⟨61, 11, 9, 38299706551699844⟩,
  ⟨61, 50, 9, 12790083061022752⟩,
  ⟨73, 27, 9, 2960003311336788919024⟩,
  ⟨73, 46, 9, 376007390538536519682⟩,
  ⟨97, 22, 9, 41671175102827201287595016456⟩,
  ⟨97, 75, 9, 20631850488791403607442564644⟩,
  ⟨109, 33, 8, 81867544214124593263320411220676⟩,
  ⟨109, 76, 8, 387911963258610264923788470651458⟩,
  ⟨157, 28, 8, 23577898658192290303371751937575595535014934064⟩,
  ⟨157, 129, 8, 37471040548731986876418391138911669952079201009⟩,
  ⟨181, 19, 8, 320509511808989975121550915103258654443965393649938571⟩,
  ⟨181, 162, 8, 1060393631665594704672819399387761605031019610571387528⟩,
  ⟨193, 81, 8, 3163271484009365306446924230304209830292824460343594213024⟩,
  ⟨193, 112, 8, 11801772900886955882023848948425137396746428377867830493218⟩,
  ⟨229, 107, 7, 402935523718972399989633778703226650681374604145712792893550093669452⟩]

def l31_20 : List (Nat × Nat) := []

theorem a31_20 : (g31_20).all (G33.approved 31 20 11) = true := by decide +kernel

theorem s31_20_0 : G33.spanB (G33.checked g31_20 l31_20) 0 128 = true := by decide +kernel

theorem s31_20_128 : G33.spanB (G33.checked g31_20 l31_20) 128 128 = true := by decide +kernel

theorem s31_20_256 : G33.spanB (G33.checked g31_20 l31_20) 256 128 = true := by decide +kernel

theorem s31_20_384 : G33.spanB (G33.checked g31_20 l31_20) 384 128 = true := by decide +kernel

theorem s31_20_512 : G33.spanB (G33.checked g31_20 l31_20) 512 128 = true := by decide +kernel

theorem s31_20_640 : G33.spanB (G33.checked g31_20 l31_20) 640 128 = true := by decide +kernel

theorem s31_20_768 : G33.spanB (G33.checked g31_20 l31_20) 768 128 = true := by decide +kernel

theorem s31_20_896 : G33.spanB (G33.checked g31_20 l31_20) 896 128 = true := by decide +kernel

theorem s31_20_1024 : G33.spanB (G33.checked g31_20 l31_20) 1024 128 = true := by decide +kernel

theorem s31_20_1152 : G33.spanB (G33.checked g31_20 l31_20) 1152 128 = true := by decide +kernel

theorem s31_20_1280 : G33.spanB (G33.checked g31_20 l31_20) 1280 128 = true := by decide +kernel

theorem s31_20_1408 : G33.spanB (G33.checked g31_20 l31_20) 1408 128 = true := by decide +kernel

theorem s31_20_1536 : G33.spanB (G33.checked g31_20 l31_20) 1536 128 = true := by decide +kernel

theorem e31_20 : ∀ j, j < 1664 → G33.checked g31_20 l31_20 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s31_20_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s31_20_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s31_20_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s31_20_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s31_20_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s31_20_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s31_20_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s31_20_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s31_20_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s31_20_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s31_20_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s31_20_1408 (by omega) (by omega)
  exact G33.readSpan s31_20_1536 (by omega) (by omega)

theorem shut31_20 : G33.Shut 11 (31, 20) :=
  G33.finish (G33.packCert g31_20 a31_20 e31_20) (by
    intro t ht
    simp [l31_20] at ht)

def g31_21 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 68766995050⟩,
  ⟨37, 31, 10, 40139601664⟩,
  ⟨61, 11, 9, 1662539082713792282⟩,
  ⟨61, 50, 9, 669198516234592352⟩,
  ⟨73, 27, 9, 7831382018530307214948⟩,
  ⟨73, 46, 9, 643240874749110788352⟩,
  ⟨97, 22, 9, 32090653283933203044476453891⟩,
  ⟨97, 75, 9, 95143076018432509207541579824⟩,
  ⟨109, 33, 8, 270488834809631834163268087287172⟩,
  ⟨109, 76, 8, 155099816367266060234367385600265⟩,
  ⟨157, 28, 8, 12335908458045321267815582980605774743510452242⟩,
  ⟨157, 129, 8, 1918077983876370129255814423168032728368162384⟩,
  ⟨181, 19, 8, 2985581858027166127011863894755259566690784511467954779⟩,
  ⟨181, 162, 8, 604430800202401544610578411248333578307009499301112351⟩,
  ⟨193, 81, 8, 6423122731881392399074541863562251672266461538075624884868⟩,
  ⟨193, 112, 8, 5253999476249732731112787942378375291058394512908539429587⟩,
  ⟨229, 107, 7, 505514838631721866616917939228302364803850549942535269281768445968394⟩,
  ⟨229, 122, 7, 757783491324464741759469988947957758644841151562995046623859443218370⟩]

def l31_21 : List (Nat × Nat) := []

theorem a31_21 : (g31_21).all (G33.approved 31 21 11) = true := by decide +kernel

theorem s31_21_0 : G33.spanB (G33.checked g31_21 l31_21) 0 128 = true := by decide +kernel

theorem s31_21_128 : G33.spanB (G33.checked g31_21 l31_21) 128 128 = true := by decide +kernel

theorem s31_21_256 : G33.spanB (G33.checked g31_21 l31_21) 256 128 = true := by decide +kernel

theorem s31_21_384 : G33.spanB (G33.checked g31_21 l31_21) 384 128 = true := by decide +kernel

theorem s31_21_512 : G33.spanB (G33.checked g31_21 l31_21) 512 128 = true := by decide +kernel

theorem s31_21_640 : G33.spanB (G33.checked g31_21 l31_21) 640 128 = true := by decide +kernel

theorem s31_21_768 : G33.spanB (G33.checked g31_21 l31_21) 768 128 = true := by decide +kernel

theorem s31_21_896 : G33.spanB (G33.checked g31_21 l31_21) 896 128 = true := by decide +kernel

theorem s31_21_1024 : G33.spanB (G33.checked g31_21 l31_21) 1024 128 = true := by decide +kernel

theorem s31_21_1152 : G33.spanB (G33.checked g31_21 l31_21) 1152 128 = true := by decide +kernel

theorem s31_21_1280 : G33.spanB (G33.checked g31_21 l31_21) 1280 128 = true := by decide +kernel

theorem s31_21_1408 : G33.spanB (G33.checked g31_21 l31_21) 1408 128 = true := by decide +kernel

theorem s31_21_1536 : G33.spanB (G33.checked g31_21 l31_21) 1536 128 = true := by decide +kernel

theorem e31_21 : ∀ j, j < 1664 → G33.checked g31_21 l31_21 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s31_21_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s31_21_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s31_21_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s31_21_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s31_21_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s31_21_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s31_21_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s31_21_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s31_21_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s31_21_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s31_21_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s31_21_1408 (by omega) (by omega)
  exact G33.readSpan s31_21_1536 (by omega) (by omega)

theorem shut31_21 : G33.Shut 11 (31, 21) :=
  G33.finish (G33.packCert g31_21 a31_21 e31_21) (by
    intro t ht
    simp [l31_21] at ht)

def g32_0 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 77319957208⟩,
  ⟨37, 31, 10, 77319957208⟩,
  ⟨61, 11, 9, 1063567616133453526⟩,
  ⟨61, 50, 9, 1063567616133453526⟩,
  ⟨73, 27, 9, 4769709749097488486942⟩,
  ⟨73, 46, 9, 4769709749097488486942⟩,
  ⟨97, 22, 9, 56964747322276977756544207374⟩,
  ⟨97, 75, 9, 56964747322276977756544207374⟩,
  ⟨109, 33, 8, 474933490997117932069542332539581⟩,
  ⟨109, 76, 8, 474933490997117932069542332539581⟩,
  ⟨157, 28, 8, 18844130049329796208924371711686891894447933675⟩,
  ⟨157, 129, 8, 18844130049329796208924371711686891894447933675⟩,
  ⟨181, 19, 8, 596807117014708474637159070276292373413537809942409816⟩,
  ⟨181, 162, 8, 596807117014708474637159070276292373413537809942409816⟩,
  ⟨193, 81, 8, 1134251090606268201717482735286153570940106722058940198470⟩,
  ⟨193, 112, 8, 1134251090606268201717482735286153570940106722058940198470⟩,
  ⟨229, 107, 7, 242962148488581112649932265351083020580414396715014303639126547784705⟩]

def l32_0 : List (Nat × Nat) := [(13307, 11259), (15355, 13307), (13307, 15355)]

theorem a32_0 : (g32_0).all (G33.approved 32 0 11) = true := by decide +kernel

theorem s32_0_0 : G33.spanB (G33.checked g32_0 l32_0) 0 128 = true := by decide +kernel

theorem s32_0_128 : G33.spanB (G33.checked g32_0 l32_0) 128 128 = true := by decide +kernel

theorem s32_0_256 : G33.spanB (G33.checked g32_0 l32_0) 256 128 = true := by decide +kernel

theorem s32_0_384 : G33.spanB (G33.checked g32_0 l32_0) 384 128 = true := by decide +kernel

theorem s32_0_512 : G33.spanB (G33.checked g32_0 l32_0) 512 128 = true := by decide +kernel

theorem s32_0_640 : G33.spanB (G33.checked g32_0 l32_0) 640 128 = true := by decide +kernel

theorem s32_0_768 : G33.spanB (G33.checked g32_0 l32_0) 768 128 = true := by decide +kernel

theorem s32_0_896 : G33.spanB (G33.checked g32_0 l32_0) 896 128 = true := by decide +kernel

theorem s32_0_1024 : G33.spanB (G33.checked g32_0 l32_0) 1024 128 = true := by decide +kernel

theorem s32_0_1152 : G33.spanB (G33.checked g32_0 l32_0) 1152 128 = true := by decide +kernel

theorem s32_0_1280 : G33.spanB (G33.checked g32_0 l32_0) 1280 128 = true := by decide +kernel

theorem s32_0_1408 : G33.spanB (G33.checked g32_0 l32_0) 1408 128 = true := by decide +kernel

theorem s32_0_1536 : G33.spanB (G33.checked g32_0 l32_0) 1536 128 = true := by decide +kernel

theorem e32_0 : ∀ j, j < 1664 → G33.checked g32_0 l32_0 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s32_0_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s32_0_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s32_0_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s32_0_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s32_0_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s32_0_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s32_0_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s32_0_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s32_0_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s32_0_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s32_0_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s32_0_1408 (by omega) (by omega)
  exact G33.readSpan s32_0_1536 (by omega) (by omega)

theorem shut32_0 : G33.Shut 11 (32, 0) :=
  G33.finish (G33.packCert g32_0 a32_0 e32_0) (by
    intro t ht
    simp only [l32_0, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · unfold G33.Costs; exact ⟨0, -64, by norm_num, by norm_num⟩
    · unfold G33.Costs; exact ⟨64, 0, by norm_num, by norm_num⟩
    · unfold G33.Costs; exact ⟨0, 64, by norm_num, by norm_num⟩)

def g32_1 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 9848526983⟩,
  ⟨37, 31, 10, 90415661193⟩,
  ⟨61, 11, 9, 1603271122103063098⟩,
  ⟨61, 50, 9, 1790210581310342348⟩,
  ⟨73, 27, 9, 2836197050213879858262⟩,
  ⟨73, 46, 9, 2704211633350644011086⟩,
  ⟨97, 22, 9, 95143076018432509207541579824⟩,
  ⟨97, 75, 9, 333780288764204729065763844⟩,
  ⟨109, 33, 8, 609428635648191612111003468475776⟩,
  ⟨109, 76, 8, 325431805614663872524353641168967⟩,
  ⟨157, 28, 8, 158800645465641717055162248972309573468575369860⟩,
  ⟨157, 129, 8, 715585660375764471200303730591360885969651361⟩,
  ⟨181, 19, 8, 3183150622141695949739475565360435169587541700151297⟩,
  ⟨181, 162, 8, 1060393631665594704672819399387761605031019610571387528⟩,
  ⟨193, 81, 8, 140254877008495243538408836411763580913535589627177449984⟩,
  ⟨193, 112, 8, 7271692053549842062725951341514963035555916926533989339912⟩,
  ⟨229, 107, 7, 482083515254383136651038824451114776858748206373295339354768389196946⟩,
  ⟨229, 122, 7, 148545253211160957979482298531344875253024480568246863465845746701312⟩,
  ⟨241, 64, 7, 2070566167809781610046172356346428234784296216509673756486518513137851760⟩,
  ⟨241, 177, 7, 633091266551434545009081714107045965717923462554922479917838426252533768⟩,
  ⟨277, 60, 7, 137217020513778801510978677870779372144572517199475710207984791024429642962478043160⟩]

def l32_1 : List (Nat × Nat) := []

theorem a32_1 : (g32_1).all (G33.approved 32 1 11) = true := by decide +kernel

theorem s32_1_0 : G33.spanB (G33.checked g32_1 l32_1) 0 128 = true := by decide +kernel

theorem s32_1_128 : G33.spanB (G33.checked g32_1 l32_1) 128 128 = true := by decide +kernel

theorem s32_1_256 : G33.spanB (G33.checked g32_1 l32_1) 256 128 = true := by decide +kernel

theorem s32_1_384 : G33.spanB (G33.checked g32_1 l32_1) 384 128 = true := by decide +kernel

theorem s32_1_512 : G33.spanB (G33.checked g32_1 l32_1) 512 128 = true := by decide +kernel

theorem s32_1_640 : G33.spanB (G33.checked g32_1 l32_1) 640 128 = true := by decide +kernel

theorem s32_1_768 : G33.spanB (G33.checked g32_1 l32_1) 768 128 = true := by decide +kernel

theorem s32_1_896 : G33.spanB (G33.checked g32_1 l32_1) 896 128 = true := by decide +kernel

theorem s32_1_1024 : G33.spanB (G33.checked g32_1 l32_1) 1024 128 = true := by decide +kernel

theorem s32_1_1152 : G33.spanB (G33.checked g32_1 l32_1) 1152 128 = true := by decide +kernel

theorem s32_1_1280 : G33.spanB (G33.checked g32_1 l32_1) 1280 128 = true := by decide +kernel

theorem s32_1_1408 : G33.spanB (G33.checked g32_1 l32_1) 1408 128 = true := by decide +kernel

theorem s32_1_1536 : G33.spanB (G33.checked g32_1 l32_1) 1536 128 = true := by decide +kernel

theorem e32_1 : ∀ j, j < 1664 → G33.checked g32_1 l32_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s32_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s32_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s32_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s32_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s32_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s32_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s32_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s32_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s32_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s32_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s32_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s32_1_1408 (by omega) (by omega)
  exact G33.readSpan s32_1_1536 (by omega) (by omega)

theorem shut32_1 : G33.Shut 11 (32, 1) :=
  G33.finish (G33.packCert g32_1 a32_1 e32_1) (by
    intro t ht
    simp [l32_1] at ht)

def g32_2 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 13043770690⟩,
  ⟨37, 31, 10, 123621212740⟩,
  ⟨61, 11, 9, 604617091728933952⟩,
  ⟨61, 50, 9, 594483983952249920⟩,
  ⟨73, 27, 9, 1125416351094983473172⟩,
  ⟨73, 46, 9, 120606546741086521527⟩,
  ⟨97, 22, 9, 20631850488791403607442564644⟩,
  ⟨97, 75, 9, 1551065606736047658585067855⟩,
  ⟨109, 33, 8, 16642257227175271927845246105698⟩,
  ⟨109, 76, 8, 41298085917313206044390311734685⟩,
  ⟨157, 28, 8, 1918005709018500718521825308562672352757862912⟩,
  ⟨157, 129, 8, 105508707492464279575094680499621129011051749446⟩,
  ⟨181, 19, 8, 23945428371062118487277975908315623664705116288845958⟩,
  ⟨181, 162, 8, 604430800202401544610578411248333578307009499301112351⟩,
  ⟨193, 81, 8, 3960312188184808484958376995345268527532291179759804664067⟩,
  ⟨193, 112, 8, 1681734267813186770218520544460664325822488282206545907790⟩,
  ⟨229, 107, 7, 15753303972547362058222728405750674079891380309504048710061845528699⟩]

def l32_2 : List (Nat × Nat) := []

theorem a32_2 : (g32_2).all (G33.approved 32 2 11) = true := by decide +kernel

theorem s32_2_0 : G33.spanB (G33.checked g32_2 l32_2) 0 128 = true := by decide +kernel

theorem s32_2_128 : G33.spanB (G33.checked g32_2 l32_2) 128 128 = true := by decide +kernel

theorem s32_2_256 : G33.spanB (G33.checked g32_2 l32_2) 256 128 = true := by decide +kernel

theorem s32_2_384 : G33.spanB (G33.checked g32_2 l32_2) 384 128 = true := by decide +kernel

theorem s32_2_512 : G33.spanB (G33.checked g32_2 l32_2) 512 128 = true := by decide +kernel

theorem s32_2_640 : G33.spanB (G33.checked g32_2 l32_2) 640 128 = true := by decide +kernel

theorem s32_2_768 : G33.spanB (G33.checked g32_2 l32_2) 768 128 = true := by decide +kernel

theorem s32_2_896 : G33.spanB (G33.checked g32_2 l32_2) 896 128 = true := by decide +kernel

theorem s32_2_1024 : G33.spanB (G33.checked g32_2 l32_2) 1024 128 = true := by decide +kernel

theorem s32_2_1152 : G33.spanB (G33.checked g32_2 l32_2) 1152 128 = true := by decide +kernel

theorem s32_2_1280 : G33.spanB (G33.checked g32_2 l32_2) 1280 128 = true := by decide +kernel

theorem s32_2_1408 : G33.spanB (G33.checked g32_2 l32_2) 1408 128 = true := by decide +kernel

theorem s32_2_1536 : G33.spanB (G33.checked g32_2 l32_2) 1536 128 = true := by decide +kernel

theorem e32_2 : ∀ j, j < 1664 → G33.checked g32_2 l32_2 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s32_2_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s32_2_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s32_2_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s32_2_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s32_2_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s32_2_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s32_2_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s32_2_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s32_2_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s32_2_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s32_2_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s32_2_1408 (by omega) (by omega)
  exact G33.readSpan s32_2_1536 (by omega) (by omega)

theorem shut32_2 : G33.Shut 11 (32, 2) :=
  G33.finish (G33.packCert g32_2 a32_2 e32_2) (by
    intro t ht
    simp [l32_2] at ht)

def g32_3 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 52078859674⟩,
  ⟨37, 31, 10, 19891106433⟩,
  ⟨61, 11, 9, 775161744931950820⟩,
  ⟨61, 50, 9, 1195726597358092429⟩,
  ⟨73, 27, 9, 526495861070182812448⟩,
  ⟨73, 46, 9, 2071387388616267469833⟩,
  ⟨97, 22, 9, 75573892214834200191837556003⟩,
  ⟨97, 75, 9, 19885357562818159289841123689⟩,
  ⟨109, 33, 8, 381367450436453319373476274618552⟩,
  ⟨109, 76, 8, 83707049769393075452886712715816⟩,
  ⟨157, 28, 8, 39305602431808642509169142266548412942443961377⟩,
  ⟨157, 129, 8, 161828368952207117777248865154734591293585371138⟩,
  ⟨181, 19, 8, 1512036031007378957380625570760439415781803323029073176⟩,
  ⟨181, 162, 8, 2511322563139503457401283041431687444063460456475291757⟩,
  ⟨193, 81, 8, 567407912678942012096987674719314212002048256311026516666⟩,
  ⟨193, 112, 8, 5052331525824761502431710072222470276184719866200903129172⟩,
  ⟨229, 107, 7, 139331829512739107185423432415632116861512109807338400032732922069024⟩]

def l32_3 : List (Nat × Nat) := []

theorem a32_3 : (g32_3).all (G33.approved 32 3 11) = true := by decide +kernel

theorem s32_3_0 : G33.spanB (G33.checked g32_3 l32_3) 0 128 = true := by decide +kernel

theorem s32_3_128 : G33.spanB (G33.checked g32_3 l32_3) 128 128 = true := by decide +kernel

theorem s32_3_256 : G33.spanB (G33.checked g32_3 l32_3) 256 128 = true := by decide +kernel

theorem s32_3_384 : G33.spanB (G33.checked g32_3 l32_3) 384 128 = true := by decide +kernel

theorem s32_3_512 : G33.spanB (G33.checked g32_3 l32_3) 512 128 = true := by decide +kernel

theorem s32_3_640 : G33.spanB (G33.checked g32_3 l32_3) 640 128 = true := by decide +kernel

theorem s32_3_768 : G33.spanB (G33.checked g32_3 l32_3) 768 128 = true := by decide +kernel

theorem s32_3_896 : G33.spanB (G33.checked g32_3 l32_3) 896 128 = true := by decide +kernel

theorem s32_3_1024 : G33.spanB (G33.checked g32_3 l32_3) 1024 128 = true := by decide +kernel

theorem s32_3_1152 : G33.spanB (G33.checked g32_3 l32_3) 1152 128 = true := by decide +kernel

theorem s32_3_1280 : G33.spanB (G33.checked g32_3 l32_3) 1280 128 = true := by decide +kernel

theorem s32_3_1408 : G33.spanB (G33.checked g32_3 l32_3) 1408 128 = true := by decide +kernel

theorem s32_3_1536 : G33.spanB (G33.checked g32_3 l32_3) 1536 128 = true := by decide +kernel

theorem e32_3 : ∀ j, j < 1664 → G33.checked g32_3 l32_3 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s32_3_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s32_3_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s32_3_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s32_3_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s32_3_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s32_3_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s32_3_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s32_3_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s32_3_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s32_3_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s32_3_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s32_3_1408 (by omega) (by omega)
  exact G33.readSpan s32_3_1536 (by omega) (by omega)

theorem shut32_3 : G33.Shut 11 (32, 3) :=
  G33.finish (G33.packCert g32_3 a32_3 e32_3) (by
    intro t ht
    simp [l32_3] at ht)

end QEG
