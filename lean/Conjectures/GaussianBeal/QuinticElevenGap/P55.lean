import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 35+0i, 35+1i, 35+2i, 35+3i, 35+4i, 35+5i, 35+6i, 35+7i, 35+8i, 35+9i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g35_0 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 17822688022⟩,
  ⟨37, 31, 10, 17822688022⟩,
  ⟨61, 11, 9, 2186671777297472330⟩,
  ⟨61, 50, 9, 2186671777297472330⟩,
  ⟨73, 27, 9, 6826606703815942367232⟩,
  ⟨73, 46, 9, 6826606703815942367232⟩,
  ⟨97, 22, 9, 12392103946405933399121402696⟩,
  ⟨97, 75, 9, 12392103946405933399121402696⟩,
  ⟨109, 33, 8, 96351449870478498583225934587464⟩,
  ⟨109, 76, 8, 96351449870478498583225934587464⟩,
  ⟨157, 28, 8, 34361209341847682697703571090245265348172481838⟩,
  ⟨157, 129, 8, 34361209341847682697703571090245265348172481838⟩,
  ⟨181, 19, 8, 438929910161461234736584722358454858744915428611461399⟩,
  ⟨181, 162, 8, 438929910161461234736584722358454858744915428611461399⟩,
  ⟨193, 81, 8, 7077172787770423005847598405861501507827649626137527477347⟩,
  ⟨193, 112, 8, 7077172787770423005847598405861501507827649626137527477347⟩,
  ⟨229, 107, 7, 438218589104691494037500466884086533273391240267673712778909283587092⟩,
  ⟨229, 122, 7, 438218589104691494037500466884086533273391240267673712778909283587092⟩,
  ⟨241, 64, 7, 1104300060200201123482409919708399232393522422339720054926145107549291584⟩]

def l35_0 : List (Nat × Nat) := []

theorem a35_0 : (g35_0).all (G33.approved 35 0 11) = true := by decide +kernel

theorem s35_0_0 : G33.spanB (G33.checked g35_0 l35_0) 0 128 = true := by decide +kernel

theorem s35_0_128 : G33.spanB (G33.checked g35_0 l35_0) 128 128 = true := by decide +kernel

theorem s35_0_256 : G33.spanB (G33.checked g35_0 l35_0) 256 128 = true := by decide +kernel

theorem s35_0_384 : G33.spanB (G33.checked g35_0 l35_0) 384 128 = true := by decide +kernel

theorem s35_0_512 : G33.spanB (G33.checked g35_0 l35_0) 512 128 = true := by decide +kernel

theorem s35_0_640 : G33.spanB (G33.checked g35_0 l35_0) 640 128 = true := by decide +kernel

theorem s35_0_768 : G33.spanB (G33.checked g35_0 l35_0) 768 128 = true := by decide +kernel

theorem s35_0_896 : G33.spanB (G33.checked g35_0 l35_0) 896 128 = true := by decide +kernel

theorem s35_0_1024 : G33.spanB (G33.checked g35_0 l35_0) 1024 128 = true := by decide +kernel

theorem s35_0_1152 : G33.spanB (G33.checked g35_0 l35_0) 1152 128 = true := by decide +kernel

theorem s35_0_1280 : G33.spanB (G33.checked g35_0 l35_0) 1280 128 = true := by decide +kernel

theorem s35_0_1408 : G33.spanB (G33.checked g35_0 l35_0) 1408 128 = true := by decide +kernel

theorem s35_0_1536 : G33.spanB (G33.checked g35_0 l35_0) 1536 128 = true := by decide +kernel

theorem e35_0 : ∀ j, j < 1664 → G33.checked g35_0 l35_0 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s35_0_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s35_0_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s35_0_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s35_0_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s35_0_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s35_0_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s35_0_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s35_0_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s35_0_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s35_0_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s35_0_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s35_0_1408 (by omega) (by omega)
  exact G33.readSpan s35_0_1536 (by omega) (by omega)

theorem shut35_0 : G33.Shut 11 (35, 0) :=
  G33.finish (G33.packCert g35_0 a35_0 e35_0) (by
    intro t ht
    simp [l35_0] at ht)

def g35_1 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 6648789004⟩,
  ⟨37, 31, 10, 10742514593⟩,
  ⟨61, 11, 9, 1764877223814909272⟩,
  ⟨61, 50, 9, 1899391567901773945⟩,
  ⟨73, 27, 9, 1296701423000696435908⟩,
  ⟨73, 46, 9, 5405527654548002844419⟩,
  ⟨97, 22, 9, 79800046049467778137407386132⟩,
  ⟨97, 75, 9, 40571903547513000413546053908⟩,
  ⟨109, 33, 8, 81290585001997024088047758150985⟩,
  ⟨109, 76, 8, 88990250625258916038749604761621⟩,
  ⟨157, 28, 8, 1439584970372340697326680165250308280678257546⟩,
  ⟨157, 129, 8, 11685957994303785874230848384937286891078356001⟩,
  ⟨181, 19, 8, 2701033820680725213173070037645703134111514740801525332⟩,
  ⟨181, 162, 8, 2539906121875022761228297268201511252370069927208478092⟩,
  ⟨193, 81, 8, 7987591059514284575424437908179196090123173530081025468752⟩,
  ⟨193, 112, 8, 9317784859275729231352399089305123684860254845392790956548⟩,
  ⟨229, 107, 7, 128535713971733737645857780730585145917659509189864086148292921311328⟩,
  ⟨229, 122, 7, 11924099482323796649412832962031656218167631465014787030182060393504⟩,
  ⟨241, 64, 7, 126088160941443324264516055290651650713284144364448615044220940956885196⟩,
  ⟨241, 177, 7, 947266507712720983311764738443370966651942520991529341045855630991163812⟩,
  ⟨277, 60, 7, 38328397503265972819899697305945979657767631877159199993320832422013828019289872072⟩]

def l35_1 : List (Nat × Nat) := []

theorem a35_1 : (g35_1).all (G33.approved 35 1 11) = true := by decide +kernel

theorem s35_1_0 : G33.spanB (G33.checked g35_1 l35_1) 0 128 = true := by decide +kernel

theorem s35_1_128 : G33.spanB (G33.checked g35_1 l35_1) 128 128 = true := by decide +kernel

theorem s35_1_256 : G33.spanB (G33.checked g35_1 l35_1) 256 128 = true := by decide +kernel

theorem s35_1_384 : G33.spanB (G33.checked g35_1 l35_1) 384 128 = true := by decide +kernel

theorem s35_1_512 : G33.spanB (G33.checked g35_1 l35_1) 512 128 = true := by decide +kernel

theorem s35_1_640 : G33.spanB (G33.checked g35_1 l35_1) 640 128 = true := by decide +kernel

theorem s35_1_768 : G33.spanB (G33.checked g35_1 l35_1) 768 128 = true := by decide +kernel

theorem s35_1_896 : G33.spanB (G33.checked g35_1 l35_1) 896 128 = true := by decide +kernel

theorem s35_1_1024 : G33.spanB (G33.checked g35_1 l35_1) 1024 128 = true := by decide +kernel

theorem s35_1_1152 : G33.spanB (G33.checked g35_1 l35_1) 1152 128 = true := by decide +kernel

theorem s35_1_1280 : G33.spanB (G33.checked g35_1 l35_1) 1280 128 = true := by decide +kernel

theorem s35_1_1408 : G33.spanB (G33.checked g35_1 l35_1) 1408 128 = true := by decide +kernel

theorem s35_1_1536 : G33.spanB (G33.checked g35_1 l35_1) 1536 128 = true := by decide +kernel

theorem e35_1 : ∀ j, j < 1664 → G33.checked g35_1 l35_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s35_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s35_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s35_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s35_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s35_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s35_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s35_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s35_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s35_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s35_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s35_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s35_1_1408 (by omega) (by omega)
  exact G33.readSpan s35_1_1536 (by omega) (by omega)

theorem shut35_1 : G33.Shut 11 (35, 1) :=
  G33.finish (G33.packCert g35_1 a35_1 e35_1) (by
    intro t ht
    simp [l35_1] at ht)

def g35_2 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 99053997589⟩,
  ⟨37, 31, 10, 1393975625⟩,
  ⟨61, 11, 9, 703134456154546388⟩,
  ⟨61, 50, 9, 227401621985423408⟩,
  ⟨73, 27, 9, 11309735114307971424⟩,
  ⟨73, 46, 9, 2827013329070809191136⟩,
  ⟨97, 22, 9, 7740642303652554564063759637⟩,
  ⟨97, 75, 9, 87197789986168170004896559796⟩,
  ⟨109, 33, 8, 155099816367266060234367385600265⟩,
  ⟨109, 76, 8, 507863664736394783188921520016944⟩,
  ⟨157, 28, 8, 2857656105944822636613012456492066598721195426⟩,
  ⟨157, 129, 8, 113657264293258176742296143962929966058993844240⟩,
  ⟨181, 19, 8, 44874908871917779898845184727203950565108505428996⟩,
  ⟨181, 162, 8, 425759920239926622052791789152678369543587003922125906⟩,
  ⟨193, 81, 8, 10258011838641101270876565592996926824643557295053442002978⟩,
  ⟨193, 112, 8, 214762172195263951072718368293061436734757097853062087726⟩,
  ⟨229, 107, 7, 647293804205830171850567755340599949339308964717812838967619217344512⟩,
  ⟨229, 122, 7, 595034623408107814493937832765341916247414461503523387489481005320304⟩,
  ⟨241, 64, 7, 1849683358950233069793347781021343381087826994878541410599180878937295890⟩,
  ⟨241, 177, 7, 507445909479650895649230048244741408983804041405527588932016187686716993⟩]

def l35_2 : List (Nat × Nat) := []

theorem a35_2 : (g35_2).all (G33.approved 35 2 11) = true := by decide +kernel

theorem s35_2_0 : G33.spanB (G33.checked g35_2 l35_2) 0 128 = true := by decide +kernel

theorem s35_2_128 : G33.spanB (G33.checked g35_2 l35_2) 128 128 = true := by decide +kernel

theorem s35_2_256 : G33.spanB (G33.checked g35_2 l35_2) 256 128 = true := by decide +kernel

theorem s35_2_384 : G33.spanB (G33.checked g35_2 l35_2) 384 128 = true := by decide +kernel

theorem s35_2_512 : G33.spanB (G33.checked g35_2 l35_2) 512 128 = true := by decide +kernel

theorem s35_2_640 : G33.spanB (G33.checked g35_2 l35_2) 640 128 = true := by decide +kernel

theorem s35_2_768 : G33.spanB (G33.checked g35_2 l35_2) 768 128 = true := by decide +kernel

theorem s35_2_896 : G33.spanB (G33.checked g35_2 l35_2) 896 128 = true := by decide +kernel

theorem s35_2_1024 : G33.spanB (G33.checked g35_2 l35_2) 1024 128 = true := by decide +kernel

theorem s35_2_1152 : G33.spanB (G33.checked g35_2 l35_2) 1152 128 = true := by decide +kernel

theorem s35_2_1280 : G33.spanB (G33.checked g35_2 l35_2) 1280 128 = true := by decide +kernel

theorem s35_2_1408 : G33.spanB (G33.checked g35_2 l35_2) 1408 128 = true := by decide +kernel

theorem s35_2_1536 : G33.spanB (G33.checked g35_2 l35_2) 1536 128 = true := by decide +kernel

theorem e35_2 : ∀ j, j < 1664 → G33.checked g35_2 l35_2 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s35_2_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s35_2_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s35_2_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s35_2_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s35_2_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s35_2_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s35_2_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s35_2_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s35_2_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s35_2_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s35_2_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s35_2_1408 (by omega) (by omega)
  exact G33.readSpan s35_2_1536 (by omega) (by omega)

theorem shut35_2 : G33.Shut 11 (35, 2) :=
  G33.finish (G33.packCert g35_2 a35_2 e35_2) (by
    intro t ht
    simp [l35_2] at ht)

def g35_3 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 40139601664⟩,
  ⟨37, 31, 10, 36777329870⟩,
  ⟨61, 11, 9, 38299706551699844⟩,
  ⟨61, 50, 9, 324260702448782214⟩,
  ⟨73, 27, 9, 1411248103568632422181⟩,
  ⟨73, 46, 9, 1256724517122068481097⟩,
  ⟨97, 22, 9, 16540569887190709953213047124⟩,
  ⟨97, 75, 9, 119229484815911279796104505620⟩,
  ⟨109, 33, 8, 387911963258610264923788470651458⟩,
  ⟨109, 76, 8, 346708517641909149893976400610825⟩,
  ⟨157, 28, 8, 114363099789032209097706909210143519880860738646⟩,
  ⟨157, 129, 8, 24101838073648755631836070427167038994877939271⟩,
  ⟨181, 19, 8, 591555591662007534316778881664065914796494231034832124⟩,
  ⟨181, 162, 8, 206715285457905217094445542095969743715462792555421929⟩,
  ⟨193, 81, 8, 151393844935268358995283470807033075396559343646140533040⟩,
  ⟨193, 112, 8, 3019234997952893257560997378512209472269065289282716075016⟩,
  ⟨229, 107, 7, 489105030967362260707970080881089827363918187048278014314130549921568⟩,
  ⟨229, 122, 7, 45201319836173112902031683798592461336636477107219311834789028399171⟩]

def l35_3 : List (Nat × Nat) := []

theorem a35_3 : (g35_3).all (G33.approved 35 3 11) = true := by decide +kernel

theorem s35_3_0 : G33.spanB (G33.checked g35_3 l35_3) 0 128 = true := by decide +kernel

theorem s35_3_128 : G33.spanB (G33.checked g35_3 l35_3) 128 128 = true := by decide +kernel

theorem s35_3_256 : G33.spanB (G33.checked g35_3 l35_3) 256 128 = true := by decide +kernel

theorem s35_3_384 : G33.spanB (G33.checked g35_3 l35_3) 384 128 = true := by decide +kernel

theorem s35_3_512 : G33.spanB (G33.checked g35_3 l35_3) 512 128 = true := by decide +kernel

theorem s35_3_640 : G33.spanB (G33.checked g35_3 l35_3) 640 128 = true := by decide +kernel

theorem s35_3_768 : G33.spanB (G33.checked g35_3 l35_3) 768 128 = true := by decide +kernel

theorem s35_3_896 : G33.spanB (G33.checked g35_3 l35_3) 896 128 = true := by decide +kernel

theorem s35_3_1024 : G33.spanB (G33.checked g35_3 l35_3) 1024 128 = true := by decide +kernel

theorem s35_3_1152 : G33.spanB (G33.checked g35_3 l35_3) 1152 128 = true := by decide +kernel

theorem s35_3_1280 : G33.spanB (G33.checked g35_3 l35_3) 1280 128 = true := by decide +kernel

theorem s35_3_1408 : G33.spanB (G33.checked g35_3 l35_3) 1408 128 = true := by decide +kernel

theorem s35_3_1536 : G33.spanB (G33.checked g35_3 l35_3) 1536 128 = true := by decide +kernel

theorem e35_3 : ∀ j, j < 1664 → G33.checked g35_3 l35_3 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s35_3_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s35_3_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s35_3_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s35_3_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s35_3_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s35_3_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s35_3_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s35_3_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s35_3_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s35_3_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s35_3_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s35_3_1408 (by omega) (by omega)
  exact G33.readSpan s35_3_1536 (by omega) (by omega)

theorem shut35_3 : G33.Shut 11 (35, 3) :=
  G33.finish (G33.packCert g35_3 a35_3 e35_3) (by
    intro t ht
    simp [l35_3] at ht)

def g35_4 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 9742504996⟩,
  ⟨37, 31, 10, 18260110379⟩,
  ⟨61, 11, 9, 1662539082713792282⟩,
  ⟨61, 50, 9, 1788329137264658925⟩,
  ⟨73, 27, 9, 2658639180022775181469⟩,
  ⟨73, 46, 9, 6041388139249378920331⟩,
  ⟨97, 22, 9, 124032571703676795661244776500⟩,
  ⟨97, 75, 9, 105393097838348297599987620200⟩,
  ⟨109, 33, 8, 40565666727246365061482986508436⟩,
  ⟨109, 76, 8, 90325443959182476842817722278800⟩,
  ⟨157, 28, 8, 48978600160710572202871745935884836333014025288⟩,
  ⟨157, 129, 8, 145592253497575138398861965976457089051588577380⟩,
  ⟨181, 19, 8, 2324196827408494127623643795919244029299721612342329472⟩,
  ⟨181, 162, 8, 1641958194210281611418570084624750604671535269286251618⟩,
  ⟨193, 81, 8, 3250450894832917822237885447861523466068382073291394270469⟩,
  ⟨193, 112, 8, 4977548757669761021236463873924611941748748582537432993540⟩,
  ⟨229, 107, 7, 1283589971412933163837739706056981799276150361632803215430485942478⟩,
  ⟨229, 122, 7, 262941935662416055648801742954834682782612587960782126256343824211044⟩]

def l35_4 : List (Nat × Nat) := []

theorem a35_4 : (g35_4).all (G33.approved 35 4 11) = true := by decide +kernel

theorem s35_4_0 : G33.spanB (G33.checked g35_4 l35_4) 0 128 = true := by decide +kernel

theorem s35_4_128 : G33.spanB (G33.checked g35_4 l35_4) 128 128 = true := by decide +kernel

theorem s35_4_256 : G33.spanB (G33.checked g35_4 l35_4) 256 128 = true := by decide +kernel

theorem s35_4_384 : G33.spanB (G33.checked g35_4 l35_4) 384 128 = true := by decide +kernel

theorem s35_4_512 : G33.spanB (G33.checked g35_4 l35_4) 512 128 = true := by decide +kernel

theorem s35_4_640 : G33.spanB (G33.checked g35_4 l35_4) 640 128 = true := by decide +kernel

theorem s35_4_768 : G33.spanB (G33.checked g35_4 l35_4) 768 128 = true := by decide +kernel

theorem s35_4_896 : G33.spanB (G33.checked g35_4 l35_4) 896 128 = true := by decide +kernel

theorem s35_4_1024 : G33.spanB (G33.checked g35_4 l35_4) 1024 128 = true := by decide +kernel

theorem s35_4_1152 : G33.spanB (G33.checked g35_4 l35_4) 1152 128 = true := by decide +kernel

theorem s35_4_1280 : G33.spanB (G33.checked g35_4 l35_4) 1280 128 = true := by decide +kernel

theorem s35_4_1408 : G33.spanB (G33.checked g35_4 l35_4) 1408 128 = true := by decide +kernel

theorem s35_4_1536 : G33.spanB (G33.checked g35_4 l35_4) 1536 128 = true := by decide +kernel

theorem e35_4 : ∀ j, j < 1664 → G33.checked g35_4 l35_4 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s35_4_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s35_4_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s35_4_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s35_4_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s35_4_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s35_4_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s35_4_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s35_4_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s35_4_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s35_4_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s35_4_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s35_4_1408 (by omega) (by omega)
  exact G33.readSpan s35_4_1536 (by omega) (by omega)

theorem shut35_4 : G33.Shut 11 (35, 4) :=
  G33.finish (G33.packCert g35_4 a35_4 e35_4) (by
    intro t ht
    simp [l35_4] at ht)

def g35_5 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 92646592514⟩,
  ⟨37, 31, 10, 29356015634⟩,
  ⟨61, 11, 9, 1935033886583836892⟩,
  ⟨61, 50, 9, 193080340280382629⟩,
  ⟨73, 27, 9, 2071387388616267469833⟩,
  ⟨73, 46, 9, 1337727298461317206153⟩,
  ⟨97, 22, 9, 90759506429972815969912382660⟩,
  ⟨97, 75, 9, 25099004005659299691764211713⟩,
  ⟨109, 33, 8, 164993530962488505303767445948224⟩,
  ⟨109, 76, 8, 20369549345152198503539020936458⟩,
  ⟨157, 28, 8, 140058439947936422738521178468008900379749561344⟩,
  ⟨157, 129, 8, 91411108505647680689564044722291894762435856014⟩,
  ⟨181, 19, 8, 1620190820173968168989003136534925580073680034087937⟩,
  ⟨181, 162, 8, 297892224377877365782636171597641836014993507527603338⟩,
  ⟨193, 81, 8, 4174231846960473948453543516639639825914012515814518905446⟩,
  ⟨193, 112, 8, 7287415203670170517672745500114205383491827722436862809094⟩,
  ⟨229, 107, 7, 377860556662503836493177706857140453845019171646274428684230176407584⟩,
  ⟨229, 122, 7, 241053461111954850455250303942262392256349931966257630545721271897669⟩,
  ⟨241, 64, 7, 566731178063835063588122499354326741334989270271304154308068451837273888⟩,
  ⟨241, 177, 7, 1042810737085895423949262177229712723883469960988791033011919257847794757⟩]

def l35_5 : List (Nat × Nat) := []

theorem a35_5 : (g35_5).all (G33.approved 35 5 11) = true := by decide +kernel

theorem s35_5_0 : G33.spanB (G33.checked g35_5 l35_5) 0 128 = true := by decide +kernel

theorem s35_5_128 : G33.spanB (G33.checked g35_5 l35_5) 128 128 = true := by decide +kernel

theorem s35_5_256 : G33.spanB (G33.checked g35_5 l35_5) 256 128 = true := by decide +kernel

theorem s35_5_384 : G33.spanB (G33.checked g35_5 l35_5) 384 128 = true := by decide +kernel

theorem s35_5_512 : G33.spanB (G33.checked g35_5 l35_5) 512 128 = true := by decide +kernel

theorem s35_5_640 : G33.spanB (G33.checked g35_5 l35_5) 640 128 = true := by decide +kernel

theorem s35_5_768 : G33.spanB (G33.checked g35_5 l35_5) 768 128 = true := by decide +kernel

theorem s35_5_896 : G33.spanB (G33.checked g35_5 l35_5) 896 128 = true := by decide +kernel

theorem s35_5_1024 : G33.spanB (G33.checked g35_5 l35_5) 1024 128 = true := by decide +kernel

theorem s35_5_1152 : G33.spanB (G33.checked g35_5 l35_5) 1152 128 = true := by decide +kernel

theorem s35_5_1280 : G33.spanB (G33.checked g35_5 l35_5) 1280 128 = true := by decide +kernel

theorem s35_5_1408 : G33.spanB (G33.checked g35_5 l35_5) 1408 128 = true := by decide +kernel

theorem s35_5_1536 : G33.spanB (G33.checked g35_5 l35_5) 1536 128 = true := by decide +kernel

theorem e35_5 : ∀ j, j < 1664 → G33.checked g35_5 l35_5 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s35_5_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s35_5_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s35_5_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s35_5_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s35_5_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s35_5_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s35_5_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s35_5_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s35_5_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s35_5_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s35_5_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s35_5_1408 (by omega) (by omega)
  exact G33.readSpan s35_5_1536 (by omega) (by omega)

theorem shut35_5 : G33.Shut 11 (35, 5) :=
  G33.finish (G33.packCert g35_5 a35_5 e35_5) (by
    intro t ht
    simp [l35_5] at ht)

def g35_6 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 73358778790⟩,
  ⟨37, 31, 10, 104258352273⟩,
  ⟨61, 11, 9, 921013671251281606⟩,
  ⟨61, 50, 9, 432490754021135874⟩,
  ⟨73, 27, 9, 120606546741086521527⟩,
  ⟨73, 46, 9, 537558683001046698596⟩,
  ⟨97, 22, 9, 13661774442040416696836605057⟩,
  ⟨97, 75, 9, 79886915695334382210901610755⟩,
  ⟨109, 33, 8, 1836796260603988185217880916624⟩,
  ⟨109, 76, 8, 25569310481363634206547344628769⟩,
  ⟨157, 28, 8, 84432191300529050790456142222058619865245346273⟩,
  ⟨157, 129, 8, 139912662195107962910052855300657285858180544402⟩,
  ⟨181, 19, 8, 629942441599400733289910077188632575567708579203987224⟩,
  ⟨181, 162, 8, 59956689066190398027682362798980437434721620227785024⟩,
  ⟨193, 81, 8, 276358340285212857102175375908041801963690698348133744906⟩,
  ⟨193, 112, 8, 1692392152110633498778711106202565119915729522739664478680⟩,
  ⟨229, 107, 7, 503882629238683695230965448801986297583385547758172032411544182333448⟩,
  ⟨229, 122, 7, 388866045263679173520008345857293622110987707209174612682689849332224⟩]

def l35_6 : List (Nat × Nat) := []

theorem a35_6 : (g35_6).all (G33.approved 35 6 11) = true := by decide +kernel

theorem s35_6_0 : G33.spanB (G33.checked g35_6 l35_6) 0 128 = true := by decide +kernel

theorem s35_6_128 : G33.spanB (G33.checked g35_6 l35_6) 128 128 = true := by decide +kernel

theorem s35_6_256 : G33.spanB (G33.checked g35_6 l35_6) 256 128 = true := by decide +kernel

theorem s35_6_384 : G33.spanB (G33.checked g35_6 l35_6) 384 128 = true := by decide +kernel

theorem s35_6_512 : G33.spanB (G33.checked g35_6 l35_6) 512 128 = true := by decide +kernel

theorem s35_6_640 : G33.spanB (G33.checked g35_6 l35_6) 640 128 = true := by decide +kernel

theorem s35_6_768 : G33.spanB (G33.checked g35_6 l35_6) 768 128 = true := by decide +kernel

theorem s35_6_896 : G33.spanB (G33.checked g35_6 l35_6) 896 128 = true := by decide +kernel

theorem s35_6_1024 : G33.spanB (G33.checked g35_6 l35_6) 1024 128 = true := by decide +kernel

theorem s35_6_1152 : G33.spanB (G33.checked g35_6 l35_6) 1152 128 = true := by decide +kernel

theorem s35_6_1280 : G33.spanB (G33.checked g35_6 l35_6) 1280 128 = true := by decide +kernel

theorem s35_6_1408 : G33.spanB (G33.checked g35_6 l35_6) 1408 128 = true := by decide +kernel

theorem s35_6_1536 : G33.spanB (G33.checked g35_6 l35_6) 1536 128 = true := by decide +kernel

theorem e35_6 : ∀ j, j < 1664 → G33.checked g35_6 l35_6 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s35_6_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s35_6_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s35_6_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s35_6_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s35_6_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s35_6_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s35_6_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s35_6_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s35_6_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s35_6_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s35_6_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s35_6_1408 (by omega) (by omega)
  exact G33.readSpan s35_6_1536 (by omega) (by omega)

theorem shut35_6 : G33.Shut 11 (35, 6) :=
  G33.finish (G33.packCert g35_6 a35_6 e35_6) (by
    intro t ht
    simp [l35_6] at ht)

def g35_7 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 109003164194⟩,
  ⟨37, 31, 10, 71555327024⟩,
  ⟨61, 11, 9, 38299293966401668⟩,
  ⟨61, 50, 9, 373253923845827346⟩,
  ⟨73, 27, 9, 2704211633350644011086⟩,
  ⟨73, 46, 9, 4792717408779564237459⟩,
  ⟨97, 22, 9, 108479940831253760641556534928⟩,
  ⟨97, 75, 9, 32211455536192159187886633⟩,
  ⟨109, 33, 8, 174959542040213265832536644378660⟩,
  ⟨109, 76, 8, 381367450436453319373476274618552⟩,
  ⟨157, 28, 8, 103632829174139907899781660920072638857449216036⟩,
  ⟨157, 129, 8, 7671697683772651953031208211191619991277011201⟩,
  ⟨181, 19, 8, 414319820551454278409494391636969083190307394575733300⟩,
  ⟨181, 162, 8, 1563266729340935691395186893626964416383093639095621152⟩,
  ⟨193, 81, 8, 2241095542755659582065314616306997790063776593246754184259⟩,
  ⟨193, 112, 8, 3058930425181305775302469746936780819857099029052872416920⟩,
  ⟨229, 107, 7, 20598948319136765712624646788587013068390513480695467963140333021292⟩,
  ⟨229, 122, 7, 444857886058257352463678391658796716945826938820632359970413145014433⟩]

def l35_7 : List (Nat × Nat) := []

theorem a35_7 : (g35_7).all (G33.approved 35 7 11) = true := by decide +kernel

theorem s35_7_0 : G33.spanB (G33.checked g35_7 l35_7) 0 128 = true := by decide +kernel

theorem s35_7_128 : G33.spanB (G33.checked g35_7 l35_7) 128 128 = true := by decide +kernel

theorem s35_7_256 : G33.spanB (G33.checked g35_7 l35_7) 256 128 = true := by decide +kernel

theorem s35_7_384 : G33.spanB (G33.checked g35_7 l35_7) 384 128 = true := by decide +kernel

theorem s35_7_512 : G33.spanB (G33.checked g35_7 l35_7) 512 128 = true := by decide +kernel

theorem s35_7_640 : G33.spanB (G33.checked g35_7 l35_7) 640 128 = true := by decide +kernel

theorem s35_7_768 : G33.spanB (G33.checked g35_7 l35_7) 768 128 = true := by decide +kernel

theorem s35_7_896 : G33.spanB (G33.checked g35_7 l35_7) 896 128 = true := by decide +kernel

theorem s35_7_1024 : G33.spanB (G33.checked g35_7 l35_7) 1024 128 = true := by decide +kernel

theorem s35_7_1152 : G33.spanB (G33.checked g35_7 l35_7) 1152 128 = true := by decide +kernel

theorem s35_7_1280 : G33.spanB (G33.checked g35_7 l35_7) 1280 128 = true := by decide +kernel

theorem s35_7_1408 : G33.spanB (G33.checked g35_7 l35_7) 1408 128 = true := by decide +kernel

theorem s35_7_1536 : G33.spanB (G33.checked g35_7 l35_7) 1536 128 = true := by decide +kernel

theorem e35_7 : ∀ j, j < 1664 → G33.checked g35_7 l35_7 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s35_7_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s35_7_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s35_7_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s35_7_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s35_7_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s35_7_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s35_7_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s35_7_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s35_7_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s35_7_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s35_7_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s35_7_1408 (by omega) (by omega)
  exact G33.readSpan s35_7_1536 (by omega) (by omega)

theorem shut35_7 : G33.Shut 11 (35, 7) :=
  G33.finish (G33.packCert g35_7 a35_7 e35_7) (by
    intro t ht
    simp [l35_7] at ht)

def g35_8 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 68766995050⟩,
  ⟨37, 31, 10, 96276644108⟩,
  ⟨61, 11, 9, 882714377284879939⟩,
  ⟨61, 50, 9, 892847448017338947⟩,
  ⟨73, 27, 9, 4769709749097488486942⟩,
  ⟨73, 46, 9, 6450925638230548794⟩,
  ⟨97, 22, 9, 41554334370764415599890547904⟩,
  ⟨97, 75, 9, 27971407857486238550571828394⟩,
  ⟨109, 33, 8, 324803369488570788625938003758084⟩,
  ⟨109, 76, 8, 16642257227175271927845246105698⟩,
  ⟨157, 28, 8, 63897945229820063372796380673413857417999026180⟩,
  ⟨157, 129, 8, 124261890590452669514548366519491846494010485937⟩,
  ⟨181, 19, 8, 2881551553454205597513931913110331792572468116584430745⟩,
  ⟨181, 162, 8, 982690876399121033385451629438339533814740245161517579⟩,
  ⟨193, 81, 8, 8003252616260083938437277996488516459415358028175700754437⟩,
  ⟨193, 112, 8, 9268925336241114564280411846173900039592697952037888872530⟩,
  ⟨229, 107, 7, 21122172177367031617604625446546316387023477729789432510505182945800⟩]

def l35_8 : List (Nat × Nat) := []

theorem a35_8 : (g35_8).all (G33.approved 35 8 11) = true := by decide +kernel

theorem s35_8_0 : G33.spanB (G33.checked g35_8 l35_8) 0 128 = true := by decide +kernel

theorem s35_8_128 : G33.spanB (G33.checked g35_8 l35_8) 128 128 = true := by decide +kernel

theorem s35_8_256 : G33.spanB (G33.checked g35_8 l35_8) 256 128 = true := by decide +kernel

theorem s35_8_384 : G33.spanB (G33.checked g35_8 l35_8) 384 128 = true := by decide +kernel

theorem s35_8_512 : G33.spanB (G33.checked g35_8 l35_8) 512 128 = true := by decide +kernel

theorem s35_8_640 : G33.spanB (G33.checked g35_8 l35_8) 640 128 = true := by decide +kernel

theorem s35_8_768 : G33.spanB (G33.checked g35_8 l35_8) 768 128 = true := by decide +kernel

theorem s35_8_896 : G33.spanB (G33.checked g35_8 l35_8) 896 128 = true := by decide +kernel

theorem s35_8_1024 : G33.spanB (G33.checked g35_8 l35_8) 1024 128 = true := by decide +kernel

theorem s35_8_1152 : G33.spanB (G33.checked g35_8 l35_8) 1152 128 = true := by decide +kernel

theorem s35_8_1280 : G33.spanB (G33.checked g35_8 l35_8) 1280 128 = true := by decide +kernel

theorem s35_8_1408 : G33.spanB (G33.checked g35_8 l35_8) 1408 128 = true := by decide +kernel

theorem s35_8_1536 : G33.spanB (G33.checked g35_8 l35_8) 1536 128 = true := by decide +kernel

theorem e35_8 : ∀ j, j < 1664 → G33.checked g35_8 l35_8 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s35_8_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s35_8_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s35_8_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s35_8_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s35_8_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s35_8_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s35_8_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s35_8_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s35_8_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s35_8_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s35_8_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s35_8_1408 (by omega) (by omega)
  exact G33.readSpan s35_8_1536 (by omega) (by omega)

theorem shut35_8 : G33.Shut 11 (35, 8) :=
  G33.finish (G33.packCert g35_8 a35_8 e35_8) (by
    intro t ht
    simp [l35_8] at ht)

def g35_9 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 38836324496⟩,
  ⟨37, 31, 10, 20804803056⟩,
  ⟨61, 11, 9, 950596522229808⟩,
  ⟨61, 50, 9, 82190738863137793⟩,
  ⟨73, 27, 9, 2836197050213879858262⟩,
  ⟨73, 46, 9, 2595568738776138860936⟩,
  ⟨97, 22, 9, 80653543111842362554224910376⟩,
  ⟨97, 75, 9, 50238520734370324090439862790⟩,
  ⟨109, 33, 8, 53727217064463888612655575110916⟩,
  ⟨109, 76, 8, 609428635648191612111003468475776⟩,
  ⟨157, 28, 8, 51447827469401498658749399391664859596070526241⟩,
  ⟨157, 129, 8, 47546601979283158576221620361872195378455954166⟩,
  ⟨181, 19, 8, 1294394507526691082372975998181775337795730309643044631⟩,
  ⟨181, 162, 8, 2183887601488727041071820033794612577819443071008516536⟩,
  ⟨193, 81, 8, 5308661196942310149702319988624384299591587488759710223011⟩,
  ⟨193, 112, 8, 6755507680737548435172380720181937781496237725448768869794⟩,
  ⟨229, 107, 7, 669054755135336140735517955774995261928036981561231501626870528885032⟩,
  ⟨229, 122, 7, 505514838631721866616917939228302364803850549942535269281768445968394⟩,
  ⟨241, 64, 7, 2115560741783221046685438778923975045202360102697043064110478979950973280⟩]

def l35_9 : List (Nat × Nat) := []

theorem a35_9 : (g35_9).all (G33.approved 35 9 11) = true := by decide +kernel

theorem s35_9_0 : G33.spanB (G33.checked g35_9 l35_9) 0 128 = true := by decide +kernel

theorem s35_9_128 : G33.spanB (G33.checked g35_9 l35_9) 128 128 = true := by decide +kernel

theorem s35_9_256 : G33.spanB (G33.checked g35_9 l35_9) 256 128 = true := by decide +kernel

theorem s35_9_384 : G33.spanB (G33.checked g35_9 l35_9) 384 128 = true := by decide +kernel

theorem s35_9_512 : G33.spanB (G33.checked g35_9 l35_9) 512 128 = true := by decide +kernel

theorem s35_9_640 : G33.spanB (G33.checked g35_9 l35_9) 640 128 = true := by decide +kernel

theorem s35_9_768 : G33.spanB (G33.checked g35_9 l35_9) 768 128 = true := by decide +kernel

theorem s35_9_896 : G33.spanB (G33.checked g35_9 l35_9) 896 128 = true := by decide +kernel

theorem s35_9_1024 : G33.spanB (G33.checked g35_9 l35_9) 1024 128 = true := by decide +kernel

theorem s35_9_1152 : G33.spanB (G33.checked g35_9 l35_9) 1152 128 = true := by decide +kernel

theorem s35_9_1280 : G33.spanB (G33.checked g35_9 l35_9) 1280 128 = true := by decide +kernel

theorem s35_9_1408 : G33.spanB (G33.checked g35_9 l35_9) 1408 128 = true := by decide +kernel

theorem s35_9_1536 : G33.spanB (G33.checked g35_9 l35_9) 1536 128 = true := by decide +kernel

theorem e35_9 : ∀ j, j < 1664 → G33.checked g35_9 l35_9 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s35_9_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s35_9_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s35_9_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s35_9_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s35_9_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s35_9_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s35_9_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s35_9_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s35_9_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s35_9_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s35_9_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s35_9_1408 (by omega) (by omega)
  exact G33.readSpan s35_9_1536 (by omega) (by omega)

theorem shut35_9 : G33.Shut 11 (35, 9) :=
  G33.finish (G33.packCert g35_9 a35_9 e35_9) (by
    intro t ht
    simp [l35_9] at ht)

end QEG
