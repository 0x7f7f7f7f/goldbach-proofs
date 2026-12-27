import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 9+7i, 9+8i, 9+9i, 10+0i, 10+1i, 10+2i, 10+3i, 10+4i, 10+5i, 10+6i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g9_7 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 19891106433⟩,
  ⟨37, 31, 10, 6648789004⟩,
  ⟨61, 11, 9, 156662828856512512⟩,
  ⟨61, 50, 9, 604617091728933952⟩,
  ⟨73, 27, 9, 5710465953238689752233⟩,
  ⟨73, 46, 9, 4983071160895038410896⟩,
  ⟨97, 22, 9, 119229484815911279796104505620⟩,
  ⟨97, 75, 9, 43511998684271588259557345938⟩,
  ⟨109, 33, 8, 381367450436453319373476274618552⟩,
  ⟨109, 76, 8, 406561044132988341075257007825429⟩,
  ⟨157, 28, 8, 139525372363633062742953753221887330083244627012⟩,
  ⟨157, 129, 8, 26987653197822706207176200676993631601267531952⟩,
  ⟨181, 19, 8, 317615300816154058805110950499013319367190954015748106⟩,
  ⟨181, 162, 8, 384456957443903258405822388134468997973234874999180854⟩,
  ⟨193, 81, 8, 490487631144667847592451894111971483351017808234601203145⟩,
  ⟨193, 112, 8, 6303938407732546630472748420024394841893163928525901416156⟩,
  ⟨229, 107, 7, 74353023714759568603213589072578471577101181516324538508174722290008⟩]

def l9_7 : List (Nat × Nat) := []

theorem a9_7 : (g9_7).all (G33.approved 9 7 11) = true := by decide +kernel

theorem s9_7_0 : G33.spanB (G33.checked g9_7 l9_7) 0 128 = true := by decide +kernel

theorem s9_7_128 : G33.spanB (G33.checked g9_7 l9_7) 128 128 = true := by decide +kernel

theorem s9_7_256 : G33.spanB (G33.checked g9_7 l9_7) 256 128 = true := by decide +kernel

theorem s9_7_384 : G33.spanB (G33.checked g9_7 l9_7) 384 128 = true := by decide +kernel

theorem s9_7_512 : G33.spanB (G33.checked g9_7 l9_7) 512 128 = true := by decide +kernel

theorem s9_7_640 : G33.spanB (G33.checked g9_7 l9_7) 640 128 = true := by decide +kernel

theorem s9_7_768 : G33.spanB (G33.checked g9_7 l9_7) 768 128 = true := by decide +kernel

theorem s9_7_896 : G33.spanB (G33.checked g9_7 l9_7) 896 128 = true := by decide +kernel

theorem s9_7_1024 : G33.spanB (G33.checked g9_7 l9_7) 1024 128 = true := by decide +kernel

theorem s9_7_1152 : G33.spanB (G33.checked g9_7 l9_7) 1152 128 = true := by decide +kernel

theorem s9_7_1280 : G33.spanB (G33.checked g9_7 l9_7) 1280 128 = true := by decide +kernel

theorem s9_7_1408 : G33.spanB (G33.checked g9_7 l9_7) 1408 128 = true := by decide +kernel

theorem s9_7_1536 : G33.spanB (G33.checked g9_7 l9_7) 1536 128 = true := by decide +kernel

theorem e9_7 : ∀ j, j < 1664 → G33.checked g9_7 l9_7 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s9_7_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s9_7_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s9_7_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s9_7_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s9_7_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s9_7_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s9_7_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s9_7_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s9_7_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s9_7_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s9_7_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s9_7_1408 (by omega) (by omega)
  exact G33.readSpan s9_7_1536 (by omega) (by omega)

theorem shut9_7 : G33.Shut 11 (9, 7) :=
  G33.finish (G33.packCert g9_7 a9_7 e9_7) (by
    intro t ht
    simp [l9_7] at ht)

def g9_8 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 123621212740⟩,
  ⟨37, 31, 10, 17822688022⟩,
  ⟨61, 11, 9, 563468302961936⟩,
  ⟨61, 50, 9, 1603271122103063098⟩,
  ⟨73, 27, 9, 8860788656999711883298⟩,
  ⟨73, 46, 9, 609089407597419709724⟩,
  ⟨97, 22, 9, 87197789986168170004896559796⟩,
  ⟨97, 75, 9, 1407690537185491805625159889⟩,
  ⟨109, 33, 8, 25569310481363634206547344628769⟩,
  ⟨109, 76, 8, 179145523669573597535401557533704⟩,
  ⟨157, 28, 8, 46757184767295398557402697608646787370013700284⟩,
  ⟨157, 129, 8, 37471040548731986876418391138911669952079201009⟩,
  ⟨181, 19, 8, 1425306250491632052727574493533623825419496433215646168⟩,
  ⟨181, 162, 8, 1061875330676870294448436695884624042578778707894286988⟩,
  ⟨193, 81, 8, 6755507680737548435172380720181937781496237725448768869794⟩,
  ⟨193, 112, 8, 8049229855567584621566459975318840743902224382968324989093⟩,
  ⟨229, 107, 7, 4450072561819815491927690689298313164302317777498650500850101125478⟩,
  ⟨229, 122, 7, 449955897708028545197946526179766626000536177872874131374747040918912⟩]

def l9_8 : List (Nat × Nat) := []

theorem a9_8 : (g9_8).all (G33.approved 9 8 11) = true := by decide +kernel

theorem s9_8_0 : G33.spanB (G33.checked g9_8 l9_8) 0 128 = true := by decide +kernel

theorem s9_8_128 : G33.spanB (G33.checked g9_8 l9_8) 128 128 = true := by decide +kernel

theorem s9_8_256 : G33.spanB (G33.checked g9_8 l9_8) 256 128 = true := by decide +kernel

theorem s9_8_384 : G33.spanB (G33.checked g9_8 l9_8) 384 128 = true := by decide +kernel

theorem s9_8_512 : G33.spanB (G33.checked g9_8 l9_8) 512 128 = true := by decide +kernel

theorem s9_8_640 : G33.spanB (G33.checked g9_8 l9_8) 640 128 = true := by decide +kernel

theorem s9_8_768 : G33.spanB (G33.checked g9_8 l9_8) 768 128 = true := by decide +kernel

theorem s9_8_896 : G33.spanB (G33.checked g9_8 l9_8) 896 128 = true := by decide +kernel

theorem s9_8_1024 : G33.spanB (G33.checked g9_8 l9_8) 1024 128 = true := by decide +kernel

theorem s9_8_1152 : G33.spanB (G33.checked g9_8 l9_8) 1152 128 = true := by decide +kernel

theorem s9_8_1280 : G33.spanB (G33.checked g9_8 l9_8) 1280 128 = true := by decide +kernel

theorem s9_8_1408 : G33.spanB (G33.checked g9_8 l9_8) 1408 128 = true := by decide +kernel

theorem s9_8_1536 : G33.spanB (G33.checked g9_8 l9_8) 1536 128 = true := by decide +kernel

theorem e9_8 : ∀ j, j < 1664 → G33.checked g9_8 l9_8 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s9_8_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s9_8_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s9_8_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s9_8_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s9_8_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s9_8_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s9_8_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s9_8_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s9_8_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s9_8_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s9_8_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s9_8_1408 (by omega) (by omega)
  exact G33.readSpan s9_8_1536 (by omega) (by omega)

theorem shut9_8 : G33.Shut 11 (9, 8) :=
  G33.finish (G33.packCert g9_8 a9_8 e9_8) (by
    intro t ht
    simp [l9_8] at ht)

def g9_9 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 90415661193⟩,
  ⟨37, 31, 10, 10742514593⟩,
  ⟨61, 11, 9, 229108037791757344⟩,
  ⟨61, 50, 9, 1063567616133453526⟩,
  ⟨73, 27, 9, 355268182360602264800⟩,
  ⟨73, 46, 9, 2808880319038849756872⟩,
  ⟨97, 22, 9, 40571903547513000413546053908⟩,
  ⟨97, 75, 9, 11663419868496300269275219434⟩,
  ⟨109, 33, 8, 20369549345152198503539020936458⟩,
  ⟨109, 76, 8, 170845938579744570213554092513964⟩,
  ⟨157, 28, 8, 55072561901212140906689924749499523144318287888⟩,
  ⟨157, 129, 8, 1918077983876370129255814423168032728368162384⟩,
  ⟨181, 19, 8, 2390081548926884939676421991822030962138771132126613985⟩,
  ⟨181, 162, 8, 143704887524031969295313018832700063066410783286003109⟩,
  ⟨193, 81, 8, 9268925336241114564280411846173900039592697952037888872530⟩,
  ⟨193, 112, 8, 8632681410538878233086087946632491372984657378172722087622⟩,
  ⟨229, 107, 7, 13593937798785677321910163405084985311529567542039408715429306503462⟩,
  ⟨229, 122, 7, 109980254030335746864345198126879981609700336771396898499437556937792⟩,
  ⟨241, 64, 7, 224515999203302522031955327074954575052168249950155873825096404149764971⟩,
  ⟨241, 177, 7, 1999943395563843964847402658862393900224377527513234446563937543555121369⟩,
  ⟨277, 60, 7, 221158534930289411434268672219835388686141637440487125662003824882663850683360873288⟩]

def l9_9 : List (Nat × Nat) := []

theorem a9_9 : (g9_9).all (G33.approved 9 9 11) = true := by decide +kernel

theorem s9_9_0 : G33.spanB (G33.checked g9_9 l9_9) 0 128 = true := by decide +kernel

theorem s9_9_128 : G33.spanB (G33.checked g9_9 l9_9) 128 128 = true := by decide +kernel

theorem s9_9_256 : G33.spanB (G33.checked g9_9 l9_9) 256 128 = true := by decide +kernel

theorem s9_9_384 : G33.spanB (G33.checked g9_9 l9_9) 384 128 = true := by decide +kernel

theorem s9_9_512 : G33.spanB (G33.checked g9_9 l9_9) 512 128 = true := by decide +kernel

theorem s9_9_640 : G33.spanB (G33.checked g9_9 l9_9) 640 128 = true := by decide +kernel

theorem s9_9_768 : G33.spanB (G33.checked g9_9 l9_9) 768 128 = true := by decide +kernel

theorem s9_9_896 : G33.spanB (G33.checked g9_9 l9_9) 896 128 = true := by decide +kernel

theorem s9_9_1024 : G33.spanB (G33.checked g9_9 l9_9) 1024 128 = true := by decide +kernel

theorem s9_9_1152 : G33.spanB (G33.checked g9_9 l9_9) 1152 128 = true := by decide +kernel

theorem s9_9_1280 : G33.spanB (G33.checked g9_9 l9_9) 1280 128 = true := by decide +kernel

theorem s9_9_1408 : G33.spanB (G33.checked g9_9 l9_9) 1408 128 = true := by decide +kernel

theorem s9_9_1536 : G33.spanB (G33.checked g9_9 l9_9) 1536 128 = true := by decide +kernel

theorem e9_9 : ∀ j, j < 1664 → G33.checked g9_9 l9_9 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s9_9_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s9_9_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s9_9_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s9_9_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s9_9_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s9_9_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s9_9_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s9_9_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s9_9_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s9_9_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s9_9_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s9_9_1408 (by omega) (by omega)
  exact G33.readSpan s9_9_1536 (by omega) (by omega)

theorem shut9_9 : G33.Shut 11 (9, 9) :=
  G33.finish (G33.packCert g9_9 a9_9 e9_9) (by
    intro t ht
    simp [l9_9] at ht)

def g10_0 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 99053997589⟩,
  ⟨37, 31, 10, 99053997589⟩,
  ⟨61, 11, 9, 594483983952249920⟩,
  ⟨61, 50, 9, 594483983952249920⟩,
  ⟨73, 27, 9, 7108071833674472001593⟩,
  ⟨73, 46, 9, 7108071833674472001593⟩,
  ⟨97, 22, 9, 333780288764204729065763844⟩,
  ⟨97, 75, 9, 333780288764204729065763844⟩,
  ⟨109, 33, 8, 16610839447268358468131596624674⟩,
  ⟨109, 76, 8, 16610839447268358468131596624674⟩,
  ⟨157, 28, 8, 25872378932048817704008294020171332603486964292⟩,
  ⟨157, 129, 8, 25872378932048817704008294020171332603486964292⟩,
  ⟨181, 19, 8, 1582630938729250064586407286402909128971770998454027010⟩,
  ⟨181, 162, 8, 1582630938729250064586407286402909128971770998454027010⟩,
  ⟨193, 81, 8, 1186258179889685127686766156884392274014403352828055671428⟩,
  ⟨193, 112, 8, 1186258179889685127686766156884392274014403352828055671428⟩,
  ⟨229, 107, 7, 107950189744312060662343189882741716384204682412106410781850646168402⟩,
  ⟨229, 122, 7, 107950189744312060662343189882741716384204682412106410781850646168402⟩]

def l10_0 : List (Nat × Nat) := []

theorem a10_0 : (g10_0).all (G33.approved 10 0 11) = true := by decide +kernel

theorem s10_0_0 : G33.spanB (G33.checked g10_0 l10_0) 0 128 = true := by decide +kernel

theorem s10_0_128 : G33.spanB (G33.checked g10_0 l10_0) 128 128 = true := by decide +kernel

theorem s10_0_256 : G33.spanB (G33.checked g10_0 l10_0) 256 128 = true := by decide +kernel

theorem s10_0_384 : G33.spanB (G33.checked g10_0 l10_0) 384 128 = true := by decide +kernel

theorem s10_0_512 : G33.spanB (G33.checked g10_0 l10_0) 512 128 = true := by decide +kernel

theorem s10_0_640 : G33.spanB (G33.checked g10_0 l10_0) 640 128 = true := by decide +kernel

theorem s10_0_768 : G33.spanB (G33.checked g10_0 l10_0) 768 128 = true := by decide +kernel

theorem s10_0_896 : G33.spanB (G33.checked g10_0 l10_0) 896 128 = true := by decide +kernel

theorem s10_0_1024 : G33.spanB (G33.checked g10_0 l10_0) 1024 128 = true := by decide +kernel

theorem s10_0_1152 : G33.spanB (G33.checked g10_0 l10_0) 1152 128 = true := by decide +kernel

theorem s10_0_1280 : G33.spanB (G33.checked g10_0 l10_0) 1280 128 = true := by decide +kernel

theorem s10_0_1408 : G33.spanB (G33.checked g10_0 l10_0) 1408 128 = true := by decide +kernel

theorem s10_0_1536 : G33.spanB (G33.checked g10_0 l10_0) 1536 128 = true := by decide +kernel

theorem e10_0 : ∀ j, j < 1664 → G33.checked g10_0 l10_0 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s10_0_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s10_0_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s10_0_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s10_0_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s10_0_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s10_0_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s10_0_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s10_0_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s10_0_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s10_0_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s10_0_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s10_0_1408 (by omega) (by omega)
  exact G33.readSpan s10_0_1536 (by omega) (by omega)

theorem shut10_0 : G33.Shut 11 (10, 0) :=
  G33.finish (G33.packCert g10_0 a10_0 e10_0) (by
    intro t ht
    simp [l10_0] at ht)

def g10_1 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 40139601664⟩,
  ⟨37, 31, 10, 6648789004⟩,
  ⟨61, 11, 9, 1790210581310342348⟩,
  ⟨61, 50, 9, 1195726597358092429⟩,
  ⟨73, 27, 9, 4836514934569817429824⟩,
  ⟨73, 46, 9, 153054368656534031105⟩,
  ⟨97, 22, 9, 56964747322276977756544207374⟩,
  ⟨97, 75, 9, 1551065606736047658585067855⟩,
  ⟨109, 33, 8, 30518026716214544694303372058561⟩,
  ⟨109, 76, 8, 36603541804409774878313322961547⟩,
  ⟨157, 28, 8, 151491938626855916565114084202950293256810202122⟩,
  ⟨157, 129, 8, 253109451623979422855683630893211514248070214⟩,
  ⟨181, 19, 8, 981855367294587464806774143557531510494671926783139855⟩,
  ⟨181, 162, 8, 290343030041830032984423472806100675930592654721163272⟩,
  ⟨193, 81, 8, 9918517766707490373537322002890497546825268702267565959188⟩,
  ⟨193, 112, 8, 858209619129711789234523272956767833506519932886344543717⟩,
  ⟨229, 107, 7, 26966739421092030974568226760974708664795440832199238057502527457308⟩]

def l10_1 : List (Nat × Nat) := []

theorem a10_1 : (g10_1).all (G33.approved 10 1 11) = true := by decide +kernel

theorem s10_1_0 : G33.spanB (G33.checked g10_1 l10_1) 0 128 = true := by decide +kernel

theorem s10_1_128 : G33.spanB (G33.checked g10_1 l10_1) 128 128 = true := by decide +kernel

theorem s10_1_256 : G33.spanB (G33.checked g10_1 l10_1) 256 128 = true := by decide +kernel

theorem s10_1_384 : G33.spanB (G33.checked g10_1 l10_1) 384 128 = true := by decide +kernel

theorem s10_1_512 : G33.spanB (G33.checked g10_1 l10_1) 512 128 = true := by decide +kernel

theorem s10_1_640 : G33.spanB (G33.checked g10_1 l10_1) 640 128 = true := by decide +kernel

theorem s10_1_768 : G33.spanB (G33.checked g10_1 l10_1) 768 128 = true := by decide +kernel

theorem s10_1_896 : G33.spanB (G33.checked g10_1 l10_1) 896 128 = true := by decide +kernel

theorem s10_1_1024 : G33.spanB (G33.checked g10_1 l10_1) 1024 128 = true := by decide +kernel

theorem s10_1_1152 : G33.spanB (G33.checked g10_1 l10_1) 1152 128 = true := by decide +kernel

theorem s10_1_1280 : G33.spanB (G33.checked g10_1 l10_1) 1280 128 = true := by decide +kernel

theorem s10_1_1408 : G33.spanB (G33.checked g10_1 l10_1) 1408 128 = true := by decide +kernel

theorem s10_1_1536 : G33.spanB (G33.checked g10_1 l10_1) 1536 128 = true := by decide +kernel

theorem e10_1 : ∀ j, j < 1664 → G33.checked g10_1 l10_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s10_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s10_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s10_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s10_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s10_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s10_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s10_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s10_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s10_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s10_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s10_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s10_1_1408 (by omega) (by omega)
  exact G33.readSpan s10_1_1536 (by omega) (by omega)

theorem shut10_1 : G33.Shut 11 (10, 1) :=
  G33.finish (G33.packCert g10_1 a10_1 e10_1) (by
    intro t ht
    simp [l10_1] at ht)

def g10_2 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 9742504996⟩,
  ⟨37, 31, 10, 17822688022⟩,
  ⟨61, 11, 9, 1063567616133453526⟩,
  ⟨61, 50, 9, 216317917686509568⟩,
  ⟨73, 27, 9, 5522498513125297529319⟩,
  ⟨73, 46, 9, 3551635395061923993860⟩,
  ⟨97, 22, 9, 95143076018432509207541579824⟩,
  ⟨97, 75, 9, 19885357562818159289841123689⟩,
  ⟨109, 33, 8, 373959421163346260502149380177999⟩,
  ⟨109, 76, 8, 355160432422227890847272169507146⟩,
  ⟨157, 28, 8, 99468219733387531960228347034070811285299724352⟩,
  ⟨157, 129, 8, 10834248528147444827066023000016749891110966493⟩,
  ⟨181, 19, 8, 1694272864339598908521883454053228298020294385798238529⟩,
  ⟨181, 162, 8, 74961025027966765446975289184066486488545996538545440⟩,
  ⟨193, 81, 8, 5824336104806011077167694830659638461667687970996304765442⟩,
  ⟨193, 112, 8, 1823685852980184039282742025068184944608593948897349656592⟩,
  ⟨229, 107, 7, 775213346695735623771318175576112278476713158396729493525266639817728⟩,
  ⟨229, 122, 7, 109722965197672814494876105248131978612574393268530581895848994686144⟩,
  ⟨241, 64, 7, 2395019682796635146854459104731747261094372093792760507635712563371541521⟩]

def l10_2 : List (Nat × Nat) := []

theorem a10_2 : (g10_2).all (G33.approved 10 2 11) = true := by decide +kernel

theorem s10_2_0 : G33.spanB (G33.checked g10_2 l10_2) 0 128 = true := by decide +kernel

theorem s10_2_128 : G33.spanB (G33.checked g10_2 l10_2) 128 128 = true := by decide +kernel

theorem s10_2_256 : G33.spanB (G33.checked g10_2 l10_2) 256 128 = true := by decide +kernel

theorem s10_2_384 : G33.spanB (G33.checked g10_2 l10_2) 384 128 = true := by decide +kernel

theorem s10_2_512 : G33.spanB (G33.checked g10_2 l10_2) 512 128 = true := by decide +kernel

theorem s10_2_640 : G33.spanB (G33.checked g10_2 l10_2) 640 128 = true := by decide +kernel

theorem s10_2_768 : G33.spanB (G33.checked g10_2 l10_2) 768 128 = true := by decide +kernel

theorem s10_2_896 : G33.spanB (G33.checked g10_2 l10_2) 896 128 = true := by decide +kernel

theorem s10_2_1024 : G33.spanB (G33.checked g10_2 l10_2) 1024 128 = true := by decide +kernel

theorem s10_2_1152 : G33.spanB (G33.checked g10_2 l10_2) 1152 128 = true := by decide +kernel

theorem s10_2_1280 : G33.spanB (G33.checked g10_2 l10_2) 1280 128 = true := by decide +kernel

theorem s10_2_1408 : G33.spanB (G33.checked g10_2 l10_2) 1408 128 = true := by decide +kernel

theorem s10_2_1536 : G33.spanB (G33.checked g10_2 l10_2) 1536 128 = true := by decide +kernel

theorem e10_2 : ∀ j, j < 1664 → G33.checked g10_2 l10_2 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s10_2_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s10_2_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s10_2_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s10_2_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s10_2_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s10_2_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s10_2_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s10_2_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s10_2_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s10_2_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s10_2_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s10_2_1408 (by omega) (by omega)
  exact G33.readSpan s10_2_1536 (by omega) (by omega)

theorem shut10_2 : G33.Shut 11 (10, 2) :=
  G33.finish (G33.packCert g10_2 a10_2 e10_2) (by
    intro t ht
    simp [l10_2] at ht)

def g10_3 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 92646592514⟩,
  ⟨37, 31, 10, 10742514593⟩,
  ⟨61, 11, 9, 1603271122103063098⟩,
  ⟨61, 50, 9, 1276035479590248621⟩,
  ⟨73, 27, 9, 4429236336294633690828⟩,
  ⟨73, 46, 9, 376007390538536519682⟩,
  ⟨97, 22, 9, 20631850488791403607442564644⟩,
  ⟨97, 75, 9, 69614881227398585202097788232⟩,
  ⟨109, 33, 8, 529894126590076699003748065411351⟩,
  ⟨109, 76, 8, 96351141808699941631406766622232⟩,
  ⟨157, 28, 8, 116730313436370813723855881243002038201592070272⟩,
  ⟨157, 129, 8, 51522389374039025155333607042327527384168544530⟩,
  ⟨181, 19, 8, 792656869650801159014918406788535405735651126255093379⟩,
  ⟨181, 162, 8, 107774007800580267613541503106605767355973159321075938⟩,
  ⟨193, 81, 8, 3630875021863926529079486768605214669053063742394415876171⟩,
  ⟨193, 112, 8, 934783089796685111699066986098068663117160417669419140168⟩,
  ⟨229, 107, 7, 33129181346612392501439527354570209969262793133500370702772063602962⟩,
  ⟨229, 122, 7, 138232360730410665609683956874844445528923764024675779217200529547974⟩,
  ⟨241, 64, 7, 1042179284687387061814087229550729789986498325067948152182467502610221120⟩,
  ⟨241, 177, 7, 1352855459563270822600329232491971520897369984883842433199427801263508050⟩]

def l10_3 : List (Nat × Nat) := []

theorem a10_3 : (g10_3).all (G33.approved 10 3 11) = true := by decide +kernel

theorem s10_3_0 : G33.spanB (G33.checked g10_3 l10_3) 0 128 = true := by decide +kernel

theorem s10_3_128 : G33.spanB (G33.checked g10_3 l10_3) 128 128 = true := by decide +kernel

theorem s10_3_256 : G33.spanB (G33.checked g10_3 l10_3) 256 128 = true := by decide +kernel

theorem s10_3_384 : G33.spanB (G33.checked g10_3 l10_3) 384 128 = true := by decide +kernel

theorem s10_3_512 : G33.spanB (G33.checked g10_3 l10_3) 512 128 = true := by decide +kernel

theorem s10_3_640 : G33.spanB (G33.checked g10_3 l10_3) 640 128 = true := by decide +kernel

theorem s10_3_768 : G33.spanB (G33.checked g10_3 l10_3) 768 128 = true := by decide +kernel

theorem s10_3_896 : G33.spanB (G33.checked g10_3 l10_3) 896 128 = true := by decide +kernel

theorem s10_3_1024 : G33.spanB (G33.checked g10_3 l10_3) 1024 128 = true := by decide +kernel

theorem s10_3_1152 : G33.spanB (G33.checked g10_3 l10_3) 1152 128 = true := by decide +kernel

theorem s10_3_1280 : G33.spanB (G33.checked g10_3 l10_3) 1280 128 = true := by decide +kernel

theorem s10_3_1408 : G33.spanB (G33.checked g10_3 l10_3) 1408 128 = true := by decide +kernel

theorem s10_3_1536 : G33.spanB (G33.checked g10_3 l10_3) 1536 128 = true := by decide +kernel

theorem e10_3 : ∀ j, j < 1664 → G33.checked g10_3 l10_3 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s10_3_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s10_3_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s10_3_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s10_3_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s10_3_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s10_3_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s10_3_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s10_3_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s10_3_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s10_3_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s10_3_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s10_3_1408 (by omega) (by omega)
  exact G33.readSpan s10_3_1536 (by omega) (by omega)

theorem shut10_3 : G33.Shut 11 (10, 3) :=
  G33.finish (G33.packCert g10_3 a10_3 e10_3) (by
    intro t ht
    simp [l10_3] at ht)

def g10_4 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 73358778790⟩,
  ⟨37, 31, 10, 1393975625⟩,
  ⟨61, 11, 9, 604617091728933952⟩,
  ⟨61, 50, 9, 1239618005210603529⟩,
  ⟨73, 27, 9, 3394617775697303962242⟩,
  ⟨73, 46, 9, 643240874749110788352⟩,
  ⟨97, 22, 9, 75573892214834200191837556003⟩,
  ⟨97, 75, 9, 7583064110334916469439283667⟩,
  ⟨109, 33, 8, 578049364083911042617880516756371⟩,
  ⟨109, 76, 8, 451284697686327999375553054408742⟩,
  ⟨157, 28, 8, 166458534156960149998875200009099958704739764248⟩,
  ⟨157, 129, 8, 45762680856417707029812792885754855800472642356⟩,
  ⟨181, 19, 8, 506970078174406243482909144799931333489398697341207061⟩,
  ⟨181, 162, 8, 781342274426544093282793141839711239375363514800671810⟩,
  ⟨193, 81, 8, 9746779490142104295258355084694100984089053304021805834266⟩,
  ⟨193, 112, 8, 10715739478188679752343020229997419001481653413224565851145⟩]

def l10_4 : List (Nat × Nat) := []

theorem a10_4 : (g10_4).all (G33.approved 10 4 11) = true := by decide +kernel

theorem s10_4_0 : G33.spanB (G33.checked g10_4 l10_4) 0 128 = true := by decide +kernel

theorem s10_4_128 : G33.spanB (G33.checked g10_4 l10_4) 128 128 = true := by decide +kernel

theorem s10_4_256 : G33.spanB (G33.checked g10_4 l10_4) 256 128 = true := by decide +kernel

theorem s10_4_384 : G33.spanB (G33.checked g10_4 l10_4) 384 128 = true := by decide +kernel

theorem s10_4_512 : G33.spanB (G33.checked g10_4 l10_4) 512 128 = true := by decide +kernel

theorem s10_4_640 : G33.spanB (G33.checked g10_4 l10_4) 640 128 = true := by decide +kernel

theorem s10_4_768 : G33.spanB (G33.checked g10_4 l10_4) 768 128 = true := by decide +kernel

theorem s10_4_896 : G33.spanB (G33.checked g10_4 l10_4) 896 128 = true := by decide +kernel

theorem s10_4_1024 : G33.spanB (G33.checked g10_4 l10_4) 1024 128 = true := by decide +kernel

theorem s10_4_1152 : G33.spanB (G33.checked g10_4 l10_4) 1152 128 = true := by decide +kernel

theorem s10_4_1280 : G33.spanB (G33.checked g10_4 l10_4) 1280 128 = true := by decide +kernel

theorem s10_4_1408 : G33.spanB (G33.checked g10_4 l10_4) 1408 128 = true := by decide +kernel

theorem s10_4_1536 : G33.spanB (G33.checked g10_4 l10_4) 1536 128 = true := by decide +kernel

theorem e10_4 : ∀ j, j < 1664 → G33.checked g10_4 l10_4 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s10_4_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s10_4_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s10_4_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s10_4_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s10_4_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s10_4_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s10_4_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s10_4_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s10_4_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s10_4_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s10_4_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s10_4_1408 (by omega) (by omega)
  exact G33.readSpan s10_4_1536 (by omega) (by omega)

theorem shut10_4 : G33.Shut 11 (10, 4) :=
  G33.finish (G33.packCert g10_4 a10_4 e10_4) (by
    intro t ht
    simp [l10_4] at ht)

def g10_5 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 109003164194⟩,
  ⟨37, 31, 10, 36777329870⟩,
  ⟨61, 11, 9, 775161744931950820⟩,
  ⟨61, 50, 9, 289180989854859826⟩,
  ⟨73, 27, 9, 5368146953049295984401⟩,
  ⟨73, 46, 9, 1560408641527979714227⟩,
  ⟨97, 22, 9, 31014698012442837261041685666⟩,
  ⟨97, 75, 9, 1245755740652270699663333040⟩,
  ⟨109, 33, 8, 20158884132999307469591362609249⟩,
  ⟨109, 76, 8, 506501370916866443328265730147665⟩,
  ⟨157, 28, 8, 5981358703418089773193257031228206795587062801⟩,
  ⟨157, 129, 8, 6739851408741242331764316286319873353404395557⟩,
  ⟨181, 19, 8, 767752950287523663504341754798947719317612423532513412⟩,
  ⟨181, 162, 8, 881736928058376413313606277782890782603012830373630020⟩,
  ⟨193, 81, 8, 3940070286545516874588271057858201045778519806259726059573⟩,
  ⟨193, 112, 8, 258520363209403925579712897537798769562432418891513856199⟩,
  ⟨229, 107, 7, 40523431803333461049242624077851919750590608854351814009257888073928⟩,
  ⟨229, 122, 7, 676623291843694711603231245667937879067212216970590418877253253398588⟩]

def l10_5 : List (Nat × Nat) := []

theorem a10_5 : (g10_5).all (G33.approved 10 5 11) = true := by decide +kernel

theorem s10_5_0 : G33.spanB (G33.checked g10_5 l10_5) 0 128 = true := by decide +kernel

theorem s10_5_128 : G33.spanB (G33.checked g10_5 l10_5) 128 128 = true := by decide +kernel

theorem s10_5_256 : G33.spanB (G33.checked g10_5 l10_5) 256 128 = true := by decide +kernel

theorem s10_5_384 : G33.spanB (G33.checked g10_5 l10_5) 384 128 = true := by decide +kernel

theorem s10_5_512 : G33.spanB (G33.checked g10_5 l10_5) 512 128 = true := by decide +kernel

theorem s10_5_640 : G33.spanB (G33.checked g10_5 l10_5) 640 128 = true := by decide +kernel

theorem s10_5_768 : G33.spanB (G33.checked g10_5 l10_5) 768 128 = true := by decide +kernel

theorem s10_5_896 : G33.spanB (G33.checked g10_5 l10_5) 896 128 = true := by decide +kernel

theorem s10_5_1024 : G33.spanB (G33.checked g10_5 l10_5) 1024 128 = true := by decide +kernel

theorem s10_5_1152 : G33.spanB (G33.checked g10_5 l10_5) 1152 128 = true := by decide +kernel

theorem s10_5_1280 : G33.spanB (G33.checked g10_5 l10_5) 1280 128 = true := by decide +kernel

theorem s10_5_1408 : G33.spanB (G33.checked g10_5 l10_5) 1408 128 = true := by decide +kernel

theorem s10_5_1536 : G33.spanB (G33.checked g10_5 l10_5) 1536 128 = true := by decide +kernel

theorem e10_5 : ∀ j, j < 1664 → G33.checked g10_5 l10_5 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s10_5_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s10_5_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s10_5_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s10_5_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s10_5_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s10_5_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s10_5_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s10_5_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s10_5_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s10_5_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s10_5_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s10_5_1408 (by omega) (by omega)
  exact G33.readSpan s10_5_1536 (by omega) (by omega)

theorem shut10_5 : G33.Shut 11 (10, 5) :=
  G33.finish (G33.packCert g10_5 a10_5 e10_5) (by
    intro t ht
    simp [l10_5] at ht)

def g10_6 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 68766995050⟩,
  ⟨37, 31, 10, 18260110379⟩,
  ⟨61, 11, 9, 480923568349519750⟩,
  ⟨61, 50, 9, 468520613507764870⟩,
  ⟨73, 27, 9, 7683623140011668966528⟩,
  ⟨73, 46, 9, 5018602448409779529758⟩,
  ⟨97, 22, 9, 124807103836035010787583079379⟩,
  ⟨97, 75, 9, 22418490548846215025273080376⟩,
  ⟨109, 33, 8, 348736702265949089667020365324992⟩,
  ⟨109, 76, 8, 206205250904079884900161323837448⟩,
  ⟨157, 28, 8, 11428544632575941582303417037531671619786917362⟩,
  ⟨157, 129, 8, 102552868538451587513692841731604528369482335267⟩,
  ⟨181, 19, 8, 2596627427917926126191489938616430316064709771383697416⟩,
  ⟨181, 162, 8, 2924717492003509746982350365457477436728738222539416860⟩,
  ⟨193, 81, 8, 1576172103420878848821837724725813251081237255117873371136⟩,
  ⟨193, 112, 8, 8704798003823829136476112882801320271732530804591205570816⟩,
  ⟨229, 107, 7, 270665779423560134371817539008124707291617545105488275684043621736578⟩,
  ⟨229, 122, 7, 377620680223477234266257756379194114592264835742499503789640489895194⟩,
  ⟨241, 64, 7, 345756710606314624826642549592982792506634310426989997542447502766769014⟩]

def l10_6 : List (Nat × Nat) := []

theorem a10_6 : (g10_6).all (G33.approved 10 6 11) = true := by decide +kernel

theorem s10_6_0 : G33.spanB (G33.checked g10_6 l10_6) 0 128 = true := by decide +kernel

theorem s10_6_128 : G33.spanB (G33.checked g10_6 l10_6) 128 128 = true := by decide +kernel

theorem s10_6_256 : G33.spanB (G33.checked g10_6 l10_6) 256 128 = true := by decide +kernel

theorem s10_6_384 : G33.spanB (G33.checked g10_6 l10_6) 384 128 = true := by decide +kernel

theorem s10_6_512 : G33.spanB (G33.checked g10_6 l10_6) 512 128 = true := by decide +kernel

theorem s10_6_640 : G33.spanB (G33.checked g10_6 l10_6) 640 128 = true := by decide +kernel

theorem s10_6_768 : G33.spanB (G33.checked g10_6 l10_6) 768 128 = true := by decide +kernel

theorem s10_6_896 : G33.spanB (G33.checked g10_6 l10_6) 896 128 = true := by decide +kernel

theorem s10_6_1024 : G33.spanB (G33.checked g10_6 l10_6) 1024 128 = true := by decide +kernel

theorem s10_6_1152 : G33.spanB (G33.checked g10_6 l10_6) 1152 128 = true := by decide +kernel

theorem s10_6_1280 : G33.spanB (G33.checked g10_6 l10_6) 1280 128 = true := by decide +kernel

theorem s10_6_1408 : G33.spanB (G33.checked g10_6 l10_6) 1408 128 = true := by decide +kernel

theorem s10_6_1536 : G33.spanB (G33.checked g10_6 l10_6) 1536 128 = true := by decide +kernel

theorem e10_6 : ∀ j, j < 1664 → G33.checked g10_6 l10_6 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s10_6_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s10_6_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s10_6_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s10_6_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s10_6_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s10_6_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s10_6_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s10_6_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s10_6_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s10_6_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s10_6_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s10_6_1408 (by omega) (by omega)
  exact G33.readSpan s10_6_1536 (by omega) (by omega)

theorem shut10_6 : G33.Shut 11 (10, 6) :=
  G33.finish (G33.packCert g10_6 a10_6 e10_6) (by
    intro t ht
    simp [l10_6] at ht)

end QEG
