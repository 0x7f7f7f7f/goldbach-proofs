import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 12+4i, 12+5i, 12+6i, 12+7i, 12+8i, 12+9i, 12+10i, 12+11i, 12+12i, 13+0i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g12_4 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 104258352273⟩,
  ⟨37, 31, 10, 46006609920⟩,
  ⟨61, 11, 9, 1752474268973154392⟩,
  ⟨61, 50, 9, 1935033886583836892⟩,
  ⟨73, 27, 9, 87929357781159085078⟩,
  ⟨73, 46, 9, 8339802586311690293848⟩,
  ⟨97, 22, 9, 16596799681247298847411634304⟩,
  ⟨97, 75, 9, 45058142330897661074510271752⟩,
  ⟨109, 33, 8, 96351449870478498583225934587464⟩,
  ⟨109, 76, 8, 16642257227175271927845246105698⟩,
  ⟨157, 28, 8, 86672544322805049545506290753727260758884246066⟩,
  ⟨157, 129, 8, 91433243333327859349338779594141128568107307542⟩,
  ⟨181, 19, 8, 768522976431734922755032553984910986803782823046106656⟩,
  ⟨181, 162, 8, 1922039806349895503282060232601409460467972087683764373⟩,
  ⟨193, 81, 8, 2209858760807146672541178691947083562315935896834978566145⟩,
  ⟨193, 112, 8, 708041387222308547692658965463381467818734540668987872755⟩,
  ⟨229, 107, 7, 297667661463054452760952140929686375124248550514049547668258669675398⟩,
  ⟨229, 122, 7, 232201731103506825005334136813895889594715477646742635087978098312133⟩,
  ⟨241, 64, 7, 1729708444129829509815276260267525073883899298771194353922129456215265347⟩,
  ⟨241, 177, 7, 231386547869104610236276273505604444953775346977898322786942031795478596⟩]

def l12_4 : List (Nat × Nat) := []

theorem a12_4 : (g12_4).all (G33.approved 12 4 11) = true := by decide +kernel

theorem s12_4_0 : G33.spanB (G33.checked g12_4 l12_4) 0 128 = true := by decide +kernel

theorem s12_4_128 : G33.spanB (G33.checked g12_4 l12_4) 128 128 = true := by decide +kernel

theorem s12_4_256 : G33.spanB (G33.checked g12_4 l12_4) 256 128 = true := by decide +kernel

theorem s12_4_384 : G33.spanB (G33.checked g12_4 l12_4) 384 128 = true := by decide +kernel

theorem s12_4_512 : G33.spanB (G33.checked g12_4 l12_4) 512 128 = true := by decide +kernel

theorem s12_4_640 : G33.spanB (G33.checked g12_4 l12_4) 640 128 = true := by decide +kernel

theorem s12_4_768 : G33.spanB (G33.checked g12_4 l12_4) 768 128 = true := by decide +kernel

theorem s12_4_896 : G33.spanB (G33.checked g12_4 l12_4) 896 128 = true := by decide +kernel

theorem s12_4_1024 : G33.spanB (G33.checked g12_4 l12_4) 1024 128 = true := by decide +kernel

theorem s12_4_1152 : G33.spanB (G33.checked g12_4 l12_4) 1152 128 = true := by decide +kernel

theorem s12_4_1280 : G33.spanB (G33.checked g12_4 l12_4) 1280 128 = true := by decide +kernel

theorem s12_4_1408 : G33.spanB (G33.checked g12_4 l12_4) 1408 128 = true := by decide +kernel

theorem s12_4_1536 : G33.spanB (G33.checked g12_4 l12_4) 1536 128 = true := by decide +kernel

theorem e12_4 : ∀ j, j < 1664 → G33.checked g12_4 l12_4 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s12_4_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s12_4_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s12_4_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s12_4_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s12_4_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s12_4_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s12_4_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s12_4_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s12_4_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s12_4_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s12_4_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s12_4_1408 (by omega) (by omega)
  exact G33.readSpan s12_4_1536 (by omega) (by omega)

theorem shut12_4 : G33.Shut 11 (12, 4) :=
  G33.finish (G33.packCert g12_4 a12_4 e12_4) (by
    intro t ht
    simp [l12_4] at ht)

def g12_5 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 29356015634⟩,
  ⟨37, 31, 10, 16743794376⟩,
  ⟨61, 11, 9, 72058043671751936⟩,
  ⟨61, 50, 9, 1662539082713792282⟩,
  ⟨73, 27, 9, 657538356078578828051⟩,
  ⟨73, 46, 9, 1939225320601191276686⟩,
  ⟨97, 22, 9, 35049380573128481008218290248⟩,
  ⟨97, 75, 9, 85041967743663665161590943933⟩,
  ⟨109, 33, 8, 81290585001997024088047758150985⟩,
  ⟨109, 76, 8, 609428635648191612111003468475776⟩,
  ⟨157, 28, 8, 17171760983789924414197347742219294884913602590⟩,
  ⟨157, 129, 8, 85664187336782294103337352207290614644667453515⟩,
  ⟨181, 19, 8, 178984607986240860841433400562558272608413539779468069⟩,
  ⟨181, 162, 8, 105649222152823322423134361332733266676342294166049410⟩,
  ⟨193, 81, 8, 5596682520812991667160552999605373997148301559447587455284⟩,
  ⟨193, 112, 8, 3475084949414115652335410206129886181291813247018971825548⟩,
  ⟨229, 107, 7, 539463046919940341877736909236024145852756375453152102450956021269192⟩,
  ⟨229, 122, 7, 257594200530695208043948206990096373663019219224465129464758140190948⟩,
  ⟨241, 64, 7, 475422235110110782067904896045191298355270675384653859108440716729716417⟩]

def l12_5 : List (Nat × Nat) := []

theorem a12_5 : (g12_5).all (G33.approved 12 5 11) = true := by decide +kernel

theorem s12_5_0 : G33.spanB (G33.checked g12_5 l12_5) 0 128 = true := by decide +kernel

theorem s12_5_128 : G33.spanB (G33.checked g12_5 l12_5) 128 128 = true := by decide +kernel

theorem s12_5_256 : G33.spanB (G33.checked g12_5 l12_5) 256 128 = true := by decide +kernel

theorem s12_5_384 : G33.spanB (G33.checked g12_5 l12_5) 384 128 = true := by decide +kernel

theorem s12_5_512 : G33.spanB (G33.checked g12_5 l12_5) 512 128 = true := by decide +kernel

theorem s12_5_640 : G33.spanB (G33.checked g12_5 l12_5) 640 128 = true := by decide +kernel

theorem s12_5_768 : G33.spanB (G33.checked g12_5 l12_5) 768 128 = true := by decide +kernel

theorem s12_5_896 : G33.spanB (G33.checked g12_5 l12_5) 896 128 = true := by decide +kernel

theorem s12_5_1024 : G33.spanB (G33.checked g12_5 l12_5) 1024 128 = true := by decide +kernel

theorem s12_5_1152 : G33.spanB (G33.checked g12_5 l12_5) 1152 128 = true := by decide +kernel

theorem s12_5_1280 : G33.spanB (G33.checked g12_5 l12_5) 1280 128 = true := by decide +kernel

theorem s12_5_1408 : G33.spanB (G33.checked g12_5 l12_5) 1408 128 = true := by decide +kernel

theorem s12_5_1536 : G33.spanB (G33.checked g12_5 l12_5) 1536 128 = true := by decide +kernel

theorem e12_5 : ∀ j, j < 1664 → G33.checked g12_5 l12_5 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s12_5_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s12_5_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s12_5_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s12_5_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s12_5_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s12_5_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s12_5_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s12_5_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s12_5_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s12_5_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s12_5_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s12_5_1408 (by omega) (by omega)
  exact G33.readSpan s12_5_1536 (by omega) (by omega)

theorem shut12_5 : G33.Shut 11 (12, 5) :=
  G33.finish (G33.packCert g12_5 a12_5 e12_5) (by
    intro t ht
    simp [l12_5] at ht)

def g12_6 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 18260110379⟩,
  ⟨37, 31, 10, 52078859674⟩,
  ⟨61, 11, 9, 108475105466098852⟩,
  ⟨61, 50, 9, 38299706551699844⟩,
  ⟨73, 27, 9, 4814652127975501103220⟩,
  ⟨73, 46, 9, 1721965954347017982722⟩,
  ⟨97, 22, 9, 79315319644837829467618476325⟩,
  ⟨97, 75, 9, 85622268134334961732016779416⟩,
  ⟨109, 33, 8, 155099816367266060234367385600265⟩,
  ⟨109, 76, 8, 474933490997117932069542332539581⟩,
  ⟨157, 28, 8, 69138146639136521150107590202821269607917376525⟩,
  ⟨157, 129, 8, 97231500344276907375400523525151235598838750179⟩,
  ⟨181, 19, 8, 354837681673794951600918664946613326939187006104156488⟩,
  ⟨181, 162, 8, 59866189920104150122531924414235871518728745258090816⟩,
  ⟨193, 81, 8, 82613944866327670186869862724916278133351046618231801857⟩,
  ⟨193, 112, 8, 801712102682781689760498792791014462517507212690914721861⟩,
  ⟨229, 107, 7, 249460586564370602997122988851978875685660950350276676724521268421528⟩]

def l12_6 : List (Nat × Nat) := []

theorem a12_6 : (g12_6).all (G33.approved 12 6 11) = true := by decide +kernel

theorem s12_6_0 : G33.spanB (G33.checked g12_6 l12_6) 0 128 = true := by decide +kernel

theorem s12_6_128 : G33.spanB (G33.checked g12_6 l12_6) 128 128 = true := by decide +kernel

theorem s12_6_256 : G33.spanB (G33.checked g12_6 l12_6) 256 128 = true := by decide +kernel

theorem s12_6_384 : G33.spanB (G33.checked g12_6 l12_6) 384 128 = true := by decide +kernel

theorem s12_6_512 : G33.spanB (G33.checked g12_6 l12_6) 512 128 = true := by decide +kernel

theorem s12_6_640 : G33.spanB (G33.checked g12_6 l12_6) 640 128 = true := by decide +kernel

theorem s12_6_768 : G33.spanB (G33.checked g12_6 l12_6) 768 128 = true := by decide +kernel

theorem s12_6_896 : G33.spanB (G33.checked g12_6 l12_6) 896 128 = true := by decide +kernel

theorem s12_6_1024 : G33.spanB (G33.checked g12_6 l12_6) 1024 128 = true := by decide +kernel

theorem s12_6_1152 : G33.spanB (G33.checked g12_6 l12_6) 1152 128 = true := by decide +kernel

theorem s12_6_1280 : G33.spanB (G33.checked g12_6 l12_6) 1280 128 = true := by decide +kernel

theorem s12_6_1408 : G33.spanB (G33.checked g12_6 l12_6) 1408 128 = true := by decide +kernel

theorem s12_6_1536 : G33.spanB (G33.checked g12_6 l12_6) 1536 128 = true := by decide +kernel

theorem e12_6 : ∀ j, j < 1664 → G33.checked g12_6 l12_6 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s12_6_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s12_6_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s12_6_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s12_6_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s12_6_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s12_6_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s12_6_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s12_6_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s12_6_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s12_6_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s12_6_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s12_6_1408 (by omega) (by omega)
  exact G33.readSpan s12_6_1536 (by omega) (by omega)

theorem shut12_6 : G33.Shut 11 (12, 6) :=
  G33.finish (G33.packCert g12_6 a12_6 e12_6) (by
    intro t ht
    simp [l12_6] at ht)

def g12_7 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 36777329870⟩,
  ⟨37, 31, 10, 13043770690⟩,
  ⟨61, 11, 9, 1337717523566825613⟩,
  ⟨61, 50, 9, 703134456154546388⟩,
  ⟨73, 27, 9, 3793690925656793210940⟩,
  ⟨73, 46, 9, 4870491368889959854168⟩,
  ⟨97, 22, 9, 120985367535822317944806848523⟩,
  ⟨97, 75, 9, 93833281100068227480159357735⟩,
  ⟨109, 33, 8, 387911963258610264923788470651458⟩,
  ⟨109, 76, 8, 325431805614663872524353641168967⟩,
  ⟨157, 28, 8, 60594959039757944029283750801999348676381721154⟩,
  ⟨157, 129, 8, 51447827469401498658749399391664859596070526241⟩,
  ⟨181, 19, 8, 892312705749142591806833340563600405193515026905043969⟩,
  ⟨181, 162, 8, 1943815449202443791439829315764316838833342713766809136⟩,
  ⟨193, 81, 8, 7928380016931740865137656718749585307208898980914647821067⟩,
  ⟨193, 112, 8, 1770640437874449466716920389635380870278100174460868896519⟩,
  ⟨229, 107, 7, 757783491324464741759469988947957758644841151562995046623859443218370⟩]

def l12_7 : List (Nat × Nat) := []

theorem a12_7 : (g12_7).all (G33.approved 12 7 11) = true := by decide +kernel

theorem s12_7_0 : G33.spanB (G33.checked g12_7 l12_7) 0 128 = true := by decide +kernel

theorem s12_7_128 : G33.spanB (G33.checked g12_7 l12_7) 128 128 = true := by decide +kernel

theorem s12_7_256 : G33.spanB (G33.checked g12_7 l12_7) 256 128 = true := by decide +kernel

theorem s12_7_384 : G33.spanB (G33.checked g12_7 l12_7) 384 128 = true := by decide +kernel

theorem s12_7_512 : G33.spanB (G33.checked g12_7 l12_7) 512 128 = true := by decide +kernel

theorem s12_7_640 : G33.spanB (G33.checked g12_7 l12_7) 640 128 = true := by decide +kernel

theorem s12_7_768 : G33.spanB (G33.checked g12_7 l12_7) 768 128 = true := by decide +kernel

theorem s12_7_896 : G33.spanB (G33.checked g12_7 l12_7) 896 128 = true := by decide +kernel

theorem s12_7_1024 : G33.spanB (G33.checked g12_7 l12_7) 1024 128 = true := by decide +kernel

theorem s12_7_1152 : G33.spanB (G33.checked g12_7 l12_7) 1152 128 = true := by decide +kernel

theorem s12_7_1280 : G33.spanB (G33.checked g12_7 l12_7) 1280 128 = true := by decide +kernel

theorem s12_7_1408 : G33.spanB (G33.checked g12_7 l12_7) 1408 128 = true := by decide +kernel

theorem s12_7_1536 : G33.spanB (G33.checked g12_7 l12_7) 1536 128 = true := by decide +kernel

theorem e12_7 : ∀ j, j < 1664 → G33.checked g12_7 l12_7 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s12_7_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s12_7_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s12_7_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s12_7_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s12_7_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s12_7_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s12_7_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s12_7_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s12_7_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s12_7_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s12_7_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s12_7_1408 (by omega) (by omega)
  exact G33.readSpan s12_7_1536 (by omega) (by omega)

theorem shut12_7 : G33.Shut 11 (12, 7) :=
  G33.finish (G33.packCert g12_7 a12_7 e12_7) (by
    intro t ht
    simp [l12_7] at ht)

def g12_8 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 1393975625⟩,
  ⟨37, 31, 10, 9848526983⟩,
  ⟨61, 11, 9, 1229485310019217672⟩,
  ⟨61, 50, 9, 1764877223814909272⟩,
  ⟨73, 27, 9, 7638467513223500274515⟩,
  ⟨73, 46, 9, 1435640605801000896612⟩,
  ⟨97, 22, 9, 11535575195864282903063429448⟩,
  ⟨97, 75, 9, 19849721686398993864824550211⟩,
  ⟨109, 33, 8, 40565666727246365061482986508436⟩,
  ⟨109, 76, 8, 41298085917313206044390311734685⟩,
  ⟨157, 28, 8, 95046494888477193679096393956387917927874877193⟩,
  ⟨157, 129, 8, 63897945229820063372796380673413857417999026180⟩,
  ⟨181, 19, 8, 1200744334068912174268369241493704485735438863477934480⟩,
  ⟨181, 162, 8, 1680670313279076411459997071601791683145914818706426146⟩,
  ⟨193, 81, 8, 6417334404670056486789171743722706641352014380723989249⟩,
  ⟨193, 112, 8, 1185098216333361396935629125511706362289743739060453581722⟩,
  ⟨229, 107, 7, 217646967962644130275686309547656366283356765115195144715500839510612⟩,
  ⟨229, 122, 7, 27829817685614744970089909318431130526695148833343054646919893033856⟩,
  ⟨241, 64, 7, 1381250497045125196827561828658114780629487111527214323919359291322032130⟩]

def l12_8 : List (Nat × Nat) := []

theorem a12_8 : (g12_8).all (G33.approved 12 8 11) = true := by decide +kernel

theorem s12_8_0 : G33.spanB (G33.checked g12_8 l12_8) 0 128 = true := by decide +kernel

theorem s12_8_128 : G33.spanB (G33.checked g12_8 l12_8) 128 128 = true := by decide +kernel

theorem s12_8_256 : G33.spanB (G33.checked g12_8 l12_8) 256 128 = true := by decide +kernel

theorem s12_8_384 : G33.spanB (G33.checked g12_8 l12_8) 384 128 = true := by decide +kernel

theorem s12_8_512 : G33.spanB (G33.checked g12_8 l12_8) 512 128 = true := by decide +kernel

theorem s12_8_640 : G33.spanB (G33.checked g12_8 l12_8) 640 128 = true := by decide +kernel

theorem s12_8_768 : G33.spanB (G33.checked g12_8 l12_8) 768 128 = true := by decide +kernel

theorem s12_8_896 : G33.spanB (G33.checked g12_8 l12_8) 896 128 = true := by decide +kernel

theorem s12_8_1024 : G33.spanB (G33.checked g12_8 l12_8) 1024 128 = true := by decide +kernel

theorem s12_8_1152 : G33.spanB (G33.checked g12_8 l12_8) 1152 128 = true := by decide +kernel

theorem s12_8_1280 : G33.spanB (G33.checked g12_8 l12_8) 1280 128 = true := by decide +kernel

theorem s12_8_1408 : G33.spanB (G33.checked g12_8 l12_8) 1408 128 = true := by decide +kernel

theorem s12_8_1536 : G33.spanB (G33.checked g12_8 l12_8) 1536 128 = true := by decide +kernel

theorem e12_8 : ∀ j, j < 1664 → G33.checked g12_8 l12_8 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s12_8_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s12_8_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s12_8_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s12_8_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s12_8_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s12_8_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s12_8_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s12_8_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s12_8_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s12_8_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s12_8_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s12_8_1408 (by omega) (by omega)
  exact G33.readSpan s12_8_1536 (by omega) (by omega)

theorem shut12_8 : G33.Shut 11 (12, 8) :=
  G33.finish (G33.packCert g12_8 a12_8 e12_8) (by
    intro t ht
    simp [l12_8] at ht)

def g12_9 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 10742514593⟩,
  ⟨37, 31, 10, 77319957208⟩,
  ⟨61, 11, 9, 951009107527985⟩,
  ⟨61, 50, 9, 2186671777297472330⟩,
  ⟨73, 27, 9, 215192750293779493250⟩,
  ⟨73, 46, 9, 4178775910927485927952⟩,
  ⟨97, 22, 9, 1559541798184799316178179944⟩,
  ⟨97, 75, 9, 32090653283933203044476453891⟩,
  ⟨109, 33, 8, 164993530962488505303767445948224⟩,
  ⟨109, 76, 8, 83707049769393075452886712715816⟩,
  ⟨157, 28, 8, 24985381199872894198717935913135973498011910958⟩,
  ⟨157, 129, 8, 103632829174139907899781660920072638857449216036⟩,
  ⟨181, 19, 8, 230685371282242289093911900229268861721979977616991310⟩,
  ⟨181, 162, 8, 551326812763817752401778793027630919338410323520537873⟩,
  ⟨193, 81, 8, 4364810775177051316890511348363686187590220237425250142364⟩,
  ⟨193, 112, 8, 9576055875681097048257147374311644569012831610943047843976⟩,
  ⟨229, 107, 7, 118179134981539557608903691904734107556425048625474145611139488304686⟩,
  ⟨229, 122, 7, 270665779423560134371817539008124707291617545105488275684043621736578⟩]

def l12_9 : List (Nat × Nat) := []

theorem a12_9 : (g12_9).all (G33.approved 12 9 11) = true := by decide +kernel

theorem s12_9_0 : G33.spanB (G33.checked g12_9 l12_9) 0 128 = true := by decide +kernel

theorem s12_9_128 : G33.spanB (G33.checked g12_9 l12_9) 128 128 = true := by decide +kernel

theorem s12_9_256 : G33.spanB (G33.checked g12_9 l12_9) 256 128 = true := by decide +kernel

theorem s12_9_384 : G33.spanB (G33.checked g12_9 l12_9) 384 128 = true := by decide +kernel

theorem s12_9_512 : G33.spanB (G33.checked g12_9 l12_9) 512 128 = true := by decide +kernel

theorem s12_9_640 : G33.spanB (G33.checked g12_9 l12_9) 640 128 = true := by decide +kernel

theorem s12_9_768 : G33.spanB (G33.checked g12_9 l12_9) 768 128 = true := by decide +kernel

theorem s12_9_896 : G33.spanB (G33.checked g12_9 l12_9) 896 128 = true := by decide +kernel

theorem s12_9_1024 : G33.spanB (G33.checked g12_9 l12_9) 1024 128 = true := by decide +kernel

theorem s12_9_1152 : G33.spanB (G33.checked g12_9 l12_9) 1152 128 = true := by decide +kernel

theorem s12_9_1280 : G33.spanB (G33.checked g12_9 l12_9) 1280 128 = true := by decide +kernel

theorem s12_9_1408 : G33.spanB (G33.checked g12_9 l12_9) 1408 128 = true := by decide +kernel

theorem s12_9_1536 : G33.spanB (G33.checked g12_9 l12_9) 1536 128 = true := by decide +kernel

theorem e12_9 : ∀ j, j < 1664 → G33.checked g12_9 l12_9 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s12_9_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s12_9_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s12_9_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s12_9_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s12_9_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s12_9_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s12_9_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s12_9_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s12_9_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s12_9_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s12_9_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s12_9_1408 (by omega) (by omega)
  exact G33.readSpan s12_9_1536 (by omega) (by omega)

theorem shut12_9 : G33.Shut 11 (12, 9) :=
  G33.finish (G33.packCert g12_9 a12_9 e12_9) (by
    intro t ht
    simp [l12_9] at ht)

def g12_10 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 17822688022⟩,
  ⟨37, 31, 10, 90415661193⟩,
  ⟨61, 11, 9, 1455791217086302987⟩,
  ⟨61, 50, 9, 1899391567901773945⟩,
  ⟨73, 27, 9, 2068636702444840593927⟩,
  ⟨73, 46, 9, 667438373662504325570⟩,
  ⟨97, 22, 9, 40869362154748009321844787276⟩,
  ⟨97, 75, 9, 41671175102827201287595016456⟩,
  ⟨109, 33, 8, 1836796260603988185217880916624⟩,
  ⟨109, 76, 8, 1473192199461777888997328066188⟩,
  ⟨157, 28, 8, 108662843486399713077484472414128347424741377668⟩,
  ⟨157, 129, 8, 84432191300529050790456142222058619865245346273⟩,
  ⟨181, 19, 8, 6151463832858578950041964164737853888053313348312230⟩,
  ⟨181, 162, 8, 1775693846708009850335206940223356619543133887476261768⟩,
  ⟨193, 81, 8, 4156896676767008071043589015755370354732020229126230377⟩,
  ⟨193, 112, 8, 1976650625004324670140817307355431229896016879044295428140⟩,
  ⟨229, 107, 7, 500625231650591763971682474600850708138492313443919506964492536561680⟩,
  ⟨229, 122, 7, 40523431803333461049242624077851919750590608854351814009257888073928⟩,
  ⟨241, 64, 7, 1797177730883604189814678502422982268176952986749280709235102676193119144⟩]

def l12_10 : List (Nat × Nat) := []

theorem a12_10 : (g12_10).all (G33.approved 12 10 11) = true := by decide +kernel

theorem s12_10_0 : G33.spanB (G33.checked g12_10 l12_10) 0 128 = true := by decide +kernel

theorem s12_10_128 : G33.spanB (G33.checked g12_10 l12_10) 128 128 = true := by decide +kernel

theorem s12_10_256 : G33.spanB (G33.checked g12_10 l12_10) 256 128 = true := by decide +kernel

theorem s12_10_384 : G33.spanB (G33.checked g12_10 l12_10) 384 128 = true := by decide +kernel

theorem s12_10_512 : G33.spanB (G33.checked g12_10 l12_10) 512 128 = true := by decide +kernel

theorem s12_10_640 : G33.spanB (G33.checked g12_10 l12_10) 640 128 = true := by decide +kernel

theorem s12_10_768 : G33.spanB (G33.checked g12_10 l12_10) 768 128 = true := by decide +kernel

theorem s12_10_896 : G33.spanB (G33.checked g12_10 l12_10) 896 128 = true := by decide +kernel

theorem s12_10_1024 : G33.spanB (G33.checked g12_10 l12_10) 1024 128 = true := by decide +kernel

theorem s12_10_1152 : G33.spanB (G33.checked g12_10 l12_10) 1152 128 = true := by decide +kernel

theorem s12_10_1280 : G33.spanB (G33.checked g12_10 l12_10) 1280 128 = true := by decide +kernel

theorem s12_10_1408 : G33.spanB (G33.checked g12_10 l12_10) 1408 128 = true := by decide +kernel

theorem s12_10_1536 : G33.spanB (G33.checked g12_10 l12_10) 1536 128 = true := by decide +kernel

theorem e12_10 : ∀ j, j < 1664 → G33.checked g12_10 l12_10 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s12_10_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s12_10_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s12_10_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s12_10_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s12_10_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s12_10_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s12_10_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s12_10_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s12_10_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s12_10_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s12_10_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s12_10_1408 (by omega) (by omega)
  exact G33.readSpan s12_10_1536 (by omega) (by omega)

theorem shut12_10 : G33.Shut 11 (12, 10) :=
  G33.finish (G33.packCert g12_10 a12_10 e12_10) (by
    intro t ht
    simp [l12_10] at ht)

def g12_11 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 6648789004⟩,
  ⟨37, 31, 10, 123621212740⟩,
  ⟨61, 11, 9, 226451025463193601⟩,
  ⟨61, 50, 9, 227401621985423408⟩,
  ⟨73, 27, 9, 60571629494693054529⟩,
  ⟨73, 46, 9, 1372442859284095565859⟩,
  ⟨97, 22, 9, 82324330750202977733311627328⟩,
  ⟨97, 75, 9, 52167569383636682353371124818⟩,
  ⟨109, 33, 8, 174959542040213265832536644378660⟩,
  ⟨109, 76, 8, 185881820950257193734588691678728⟩,
  ⟨157, 28, 8, 86353536751783019907322077148383065491361517616⟩,
  ⟨157, 129, 8, 140058439947936422738521178468008900379749561344⟩,
  ⟨181, 19, 8, 440520138624274294130209803831965941829581617350449425⟩,
  ⟨181, 162, 8, 1188939004195210274922554640054197216632584362630727766⟩,
  ⟨193, 81, 8, 332585480859667782587200886657650396281003204464527810672⟩,
  ⟨193, 112, 8, 537194342145209735184636368959082173073885575612029010436⟩,
  ⟨229, 107, 7, 378541022293695533818107345734087377090989894949973354548631238443027⟩,
  ⟨229, 122, 7, 488215922731276771341633076130638424255771198306395661593331208198⟩,
  ⟨241, 64, 7, 1237786827161358190845624347234943994353319412780775008414866922803429504⟩]

def l12_11 : List (Nat × Nat) := []

theorem a12_11 : (g12_11).all (G33.approved 12 11 11) = true := by decide +kernel

theorem s12_11_0 : G33.spanB (G33.checked g12_11 l12_11) 0 128 = true := by decide +kernel

theorem s12_11_128 : G33.spanB (G33.checked g12_11 l12_11) 128 128 = true := by decide +kernel

theorem s12_11_256 : G33.spanB (G33.checked g12_11 l12_11) 256 128 = true := by decide +kernel

theorem s12_11_384 : G33.spanB (G33.checked g12_11 l12_11) 384 128 = true := by decide +kernel

theorem s12_11_512 : G33.spanB (G33.checked g12_11 l12_11) 512 128 = true := by decide +kernel

theorem s12_11_640 : G33.spanB (G33.checked g12_11 l12_11) 640 128 = true := by decide +kernel

theorem s12_11_768 : G33.spanB (G33.checked g12_11 l12_11) 768 128 = true := by decide +kernel

theorem s12_11_896 : G33.spanB (G33.checked g12_11 l12_11) 896 128 = true := by decide +kernel

theorem s12_11_1024 : G33.spanB (G33.checked g12_11 l12_11) 1024 128 = true := by decide +kernel

theorem s12_11_1152 : G33.spanB (G33.checked g12_11 l12_11) 1152 128 = true := by decide +kernel

theorem s12_11_1280 : G33.spanB (G33.checked g12_11 l12_11) 1280 128 = true := by decide +kernel

theorem s12_11_1408 : G33.spanB (G33.checked g12_11 l12_11) 1408 128 = true := by decide +kernel

theorem s12_11_1536 : G33.spanB (G33.checked g12_11 l12_11) 1536 128 = true := by decide +kernel

theorem e12_11 : ∀ j, j < 1664 → G33.checked g12_11 l12_11 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s12_11_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s12_11_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s12_11_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s12_11_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s12_11_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s12_11_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s12_11_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s12_11_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s12_11_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s12_11_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s12_11_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s12_11_1408 (by omega) (by omega)
  exact G33.readSpan s12_11_1536 (by omega) (by omega)

theorem shut12_11 : G33.Shut 11 (12, 11) :=
  G33.finish (G33.packCert g12_11 a12_11 e12_11) (by
    intro t ht
    simp [l12_11] at ht)

def g12_12 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 99053997589⟩,
  ⟨37, 31, 10, 19891106433⟩,
  ⟨61, 11, 9, 298751078958105122⟩,
  ⟨61, 50, 9, 324260702448782214⟩,
  ⟨73, 27, 9, 2405575522276334126092⟩,
  ⟨73, 46, 9, 907479021627943821580⟩,
  ⟨97, 22, 9, 104639783245430526952011351274⟩,
  ⟨97, 75, 9, 80653543111842362554224910376⟩,
  ⟨109, 33, 8, 324803369488570788625938003758084⟩,
  ⟨109, 76, 8, 20653804141633892945455143798940⟩,
  ⟨157, 28, 8, 26552001849158782845212990322110844904469252232⟩,
  ⟨157, 129, 8, 48978600160710572202871745935884836333014025288⟩,
  ⟨181, 19, 8, 96085346683763343331007303114815000419006472619820037⟩,
  ⟨181, 162, 8, 2503026347203611832617653667375370606087828681519344201⟩,
  ⟨193, 81, 8, 5232823652585093364371265604761155913190632262439113232386⟩,
  ⟨193, 112, 8, 3268087421155552635273902008966981111267324150845737844354⟩,
  ⟨229, 107, 7, 651149748268955998839176288432577947734950835225742419127159849231266⟩,
  ⟨229, 122, 7, 33129181346612392501439527354570209969262793133500370702772063602962⟩,
  ⟨241, 64, 7, 535808406584274435460104397661849792390187647453824113566614851950110793⟩,
  ⟨241, 177, 7, 2215484235723601252816452578506226894358660246245050591328356177100997639⟩,
  ⟨277, 60, 7, 21149631808131264250133436138541848248056388208238690921788007635373781554718946478⟩]

def l12_12 : List (Nat × Nat) := []

theorem a12_12 : (g12_12).all (G33.approved 12 12 11) = true := by decide +kernel

theorem s12_12_0 : G33.spanB (G33.checked g12_12 l12_12) 0 128 = true := by decide +kernel

theorem s12_12_128 : G33.spanB (G33.checked g12_12 l12_12) 128 128 = true := by decide +kernel

theorem s12_12_256 : G33.spanB (G33.checked g12_12 l12_12) 256 128 = true := by decide +kernel

theorem s12_12_384 : G33.spanB (G33.checked g12_12 l12_12) 384 128 = true := by decide +kernel

theorem s12_12_512 : G33.spanB (G33.checked g12_12 l12_12) 512 128 = true := by decide +kernel

theorem s12_12_640 : G33.spanB (G33.checked g12_12 l12_12) 640 128 = true := by decide +kernel

theorem s12_12_768 : G33.spanB (G33.checked g12_12 l12_12) 768 128 = true := by decide +kernel

theorem s12_12_896 : G33.spanB (G33.checked g12_12 l12_12) 896 128 = true := by decide +kernel

theorem s12_12_1024 : G33.spanB (G33.checked g12_12 l12_12) 1024 128 = true := by decide +kernel

theorem s12_12_1152 : G33.spanB (G33.checked g12_12 l12_12) 1152 128 = true := by decide +kernel

theorem s12_12_1280 : G33.spanB (G33.checked g12_12 l12_12) 1280 128 = true := by decide +kernel

theorem s12_12_1408 : G33.spanB (G33.checked g12_12 l12_12) 1408 128 = true := by decide +kernel

theorem s12_12_1536 : G33.spanB (G33.checked g12_12 l12_12) 1536 128 = true := by decide +kernel

theorem e12_12 : ∀ j, j < 1664 → G33.checked g12_12 l12_12 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s12_12_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s12_12_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s12_12_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s12_12_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s12_12_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s12_12_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s12_12_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s12_12_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s12_12_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s12_12_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s12_12_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s12_12_1408 (by omega) (by omega)
  exact G33.readSpan s12_12_1536 (by omega) (by omega)

theorem shut12_12 : G33.Shut 11 (12, 12) :=
  G33.finish (G33.packCert g12_12 a12_12 e12_12) (by
    intro t ht
    simp [l12_12] at ht)

def g13_0 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 52078859674⟩,
  ⟨37, 31, 10, 52078859674⟩,
  ⟨61, 11, 9, 227401621985423408⟩,
  ⟨61, 50, 9, 227401621985423408⟩,
  ⟨73, 27, 9, 1125416351094983473172⟩,
  ⟨73, 46, 9, 1125416351094983473172⟩,
  ⟨97, 22, 9, 40571903547513000413546053908⟩,
  ⟨97, 75, 9, 40571903547513000413546053908⟩,
  ⟨109, 33, 8, 507080199585290615445975003562138⟩,
  ⟨109, 76, 8, 507080199585290615445975003562138⟩,
  ⟨157, 28, 8, 7144806690456148772326990073539263760498848264⟩,
  ⟨157, 129, 8, 7144806690456148772326990073539263760498848264⟩,
  ⟨181, 19, 8, 1060393631665594704672819399387761605031019610571387528⟩,
  ⟨181, 162, 8, 1060393631665594704672819399387761605031019610571387528⟩,
  ⟨193, 81, 8, 10005233026723910256037644117493686512689491044643638632865⟩,
  ⟨193, 112, 8, 10005233026723910256037644117493686512689491044643638632865⟩,
  ⟨229, 107, 7, 6852206746528340846284445383659033681151348873775576728269425306377⟩,
  ⟨229, 122, 7, 6852206746528340846284445383659033681151348873775576728269425306377⟩,
  ⟨241, 64, 7, 663224800572404869338759982298029121927554425815144308434451113642819668⟩]

def l13_0 : List (Nat × Nat) := []

theorem a13_0 : (g13_0).all (G33.approved 13 0 11) = true := by decide +kernel

theorem s13_0_0 : G33.spanB (G33.checked g13_0 l13_0) 0 128 = true := by decide +kernel

theorem s13_0_128 : G33.spanB (G33.checked g13_0 l13_0) 128 128 = true := by decide +kernel

theorem s13_0_256 : G33.spanB (G33.checked g13_0 l13_0) 256 128 = true := by decide +kernel

theorem s13_0_384 : G33.spanB (G33.checked g13_0 l13_0) 384 128 = true := by decide +kernel

theorem s13_0_512 : G33.spanB (G33.checked g13_0 l13_0) 512 128 = true := by decide +kernel

theorem s13_0_640 : G33.spanB (G33.checked g13_0 l13_0) 640 128 = true := by decide +kernel

theorem s13_0_768 : G33.spanB (G33.checked g13_0 l13_0) 768 128 = true := by decide +kernel

theorem s13_0_896 : G33.spanB (G33.checked g13_0 l13_0) 896 128 = true := by decide +kernel

theorem s13_0_1024 : G33.spanB (G33.checked g13_0 l13_0) 1024 128 = true := by decide +kernel

theorem s13_0_1152 : G33.spanB (G33.checked g13_0 l13_0) 1152 128 = true := by decide +kernel

theorem s13_0_1280 : G33.spanB (G33.checked g13_0 l13_0) 1280 128 = true := by decide +kernel

theorem s13_0_1408 : G33.spanB (G33.checked g13_0 l13_0) 1408 128 = true := by decide +kernel

theorem s13_0_1536 : G33.spanB (G33.checked g13_0 l13_0) 1536 128 = true := by decide +kernel

theorem e13_0 : ∀ j, j < 1664 → G33.checked g13_0 l13_0 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s13_0_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s13_0_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s13_0_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s13_0_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s13_0_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s13_0_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s13_0_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s13_0_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s13_0_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s13_0_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s13_0_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s13_0_1408 (by omega) (by omega)
  exact G33.readSpan s13_0_1536 (by omega) (by omega)

theorem shut13_0 : G33.Shut 11 (13, 0) :=
  G33.finish (G33.packCert g13_0 a13_0 e13_0) (by
    intro t ht
    simp [l13_0] at ht)

end QEG
