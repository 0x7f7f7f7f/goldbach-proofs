import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 13+11i, 13+12i, 13+13i, 14+0i, 14+1i, 14+2i, 14+3i, 14+4i, 14+5i, 14+6i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g13_11 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 29356015634⟩,
  ⟨37, 31, 10, 996165284⟩,
  ⟨61, 11, 9, 950596522229808⟩,
  ⟨61, 50, 9, 75278037629529392⟩,
  ⟨73, 27, 9, 4429236336294633690828⟩,
  ⟨73, 46, 9, 5405527654548002844419⟩,
  ⟨97, 22, 9, 52167569383636682353371124818⟩,
  ⟨97, 75, 9, 23329864984186832636912943184⟩,
  ⟨109, 33, 8, 334680199941382779427446386383384⟩,
  ⟨109, 76, 8, 36603541804409774878313322961547⟩,
  ⟨157, 28, 8, 11685957994303785874230848384937286891078356001⟩,
  ⟨157, 129, 8, 2677516908446715109978901400375893145193358808⟩,
  ⟨181, 19, 8, 1680670313279076411459997071601791683145914818706426146⟩,
  ⟨181, 162, 8, 677631818506780910068673105407840271305851514321484314⟩,
  ⟨193, 81, 8, 3534618845606636358367404294962689549844913594803430703456⟩,
  ⟨193, 112, 8, 819415953342193991267431132698788734856868609345651966529⟩,
  ⟨229, 107, 7, 30599469811028655836307794559328263582692634557432629332577724950560⟩,
  ⟨229, 122, 7, 28901707326676171625139627027838054641217925446603807332498768333828⟩,
  ⟨241, 64, 7, 470184842493128924882754622159290264545964977294181553241971628791892999⟩]

def l13_11 : List (Nat × Nat) := []

theorem a13_11 : (g13_11).all (G33.approved 13 11 11) = true := by decide +kernel

theorem s13_11_0 : G33.spanB (G33.checked g13_11 l13_11) 0 128 = true := by decide +kernel

theorem s13_11_128 : G33.spanB (G33.checked g13_11 l13_11) 128 128 = true := by decide +kernel

theorem s13_11_256 : G33.spanB (G33.checked g13_11 l13_11) 256 128 = true := by decide +kernel

theorem s13_11_384 : G33.spanB (G33.checked g13_11 l13_11) 384 128 = true := by decide +kernel

theorem s13_11_512 : G33.spanB (G33.checked g13_11 l13_11) 512 128 = true := by decide +kernel

theorem s13_11_640 : G33.spanB (G33.checked g13_11 l13_11) 640 128 = true := by decide +kernel

theorem s13_11_768 : G33.spanB (G33.checked g13_11 l13_11) 768 128 = true := by decide +kernel

theorem s13_11_896 : G33.spanB (G33.checked g13_11 l13_11) 896 128 = true := by decide +kernel

theorem s13_11_1024 : G33.spanB (G33.checked g13_11 l13_11) 1024 128 = true := by decide +kernel

theorem s13_11_1152 : G33.spanB (G33.checked g13_11 l13_11) 1152 128 = true := by decide +kernel

theorem s13_11_1280 : G33.spanB (G33.checked g13_11 l13_11) 1280 128 = true := by decide +kernel

theorem s13_11_1408 : G33.spanB (G33.checked g13_11 l13_11) 1408 128 = true := by decide +kernel

theorem s13_11_1536 : G33.spanB (G33.checked g13_11 l13_11) 1536 128 = true := by decide +kernel

theorem e13_11 : ∀ j, j < 1664 → G33.checked g13_11 l13_11 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s13_11_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s13_11_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s13_11_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s13_11_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s13_11_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s13_11_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s13_11_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s13_11_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s13_11_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s13_11_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s13_11_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s13_11_1408 (by omega) (by omega)
  exact G33.readSpan s13_11_1536 (by omega) (by omega)

theorem shut13_11 : G33.Shut 11 (13, 11) :=
  G33.finish (G33.packCert g13_11 a13_11 e13_11) (by
    intro t ht
    simp [l13_11] at ht)

def g13_12 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 18260110379⟩,
  ⟨37, 31, 10, 38836324496⟩,
  ⟨61, 11, 9, 955159924716972899⟩,
  ⟨61, 50, 9, 2657387869636897⟩,
  ⟨73, 27, 9, 3394617775697303962242⟩,
  ⟨73, 46, 9, 2827013329070809191136⟩,
  ⟨97, 22, 9, 41671175102827201287595016456⟩,
  ⟨97, 75, 9, 49894846123303265566216842754⟩,
  ⟨109, 33, 8, 238793683348706957236184988074759⟩,
  ⟨109, 76, 8, 355160432422227890847272169507146⟩,
  ⟨157, 28, 8, 34361209341847682697703571090245265348172481838⟩,
  ⟨157, 129, 8, 12335908458045321267815582980605774743510452242⟩,
  ⟨181, 19, 8, 1943815449202443791439829315764316838833342713766809136⟩,
  ⟨181, 162, 8, 808497592943986612962760419347855823932221679981303904⟩,
  ⟨193, 81, 8, 3433288755310700582451327878940558926126939936247639187977⟩,
  ⟨193, 112, 8, 1002301545606145455651693132417735695869604662917448664642⟩,
  ⟨229, 107, 7, 17205476697099854417294886084265030377448574087196699254099662237986⟩,
  ⟨229, 122, 7, 648307783464355114741448415638550939972918756465299439594877996894360⟩]

def l13_12 : List (Nat × Nat) := []

theorem a13_12 : (g13_12).all (G33.approved 13 12 11) = true := by decide +kernel

theorem s13_12_0 : G33.spanB (G33.checked g13_12 l13_12) 0 128 = true := by decide +kernel

theorem s13_12_128 : G33.spanB (G33.checked g13_12 l13_12) 128 128 = true := by decide +kernel

theorem s13_12_256 : G33.spanB (G33.checked g13_12 l13_12) 256 128 = true := by decide +kernel

theorem s13_12_384 : G33.spanB (G33.checked g13_12 l13_12) 384 128 = true := by decide +kernel

theorem s13_12_512 : G33.spanB (G33.checked g13_12 l13_12) 512 128 = true := by decide +kernel

theorem s13_12_640 : G33.spanB (G33.checked g13_12 l13_12) 640 128 = true := by decide +kernel

theorem s13_12_768 : G33.spanB (G33.checked g13_12 l13_12) 768 128 = true := by decide +kernel

theorem s13_12_896 : G33.spanB (G33.checked g13_12 l13_12) 896 128 = true := by decide +kernel

theorem s13_12_1024 : G33.spanB (G33.checked g13_12 l13_12) 1024 128 = true := by decide +kernel

theorem s13_12_1152 : G33.spanB (G33.checked g13_12 l13_12) 1152 128 = true := by decide +kernel

theorem s13_12_1280 : G33.spanB (G33.checked g13_12 l13_12) 1280 128 = true := by decide +kernel

theorem s13_12_1408 : G33.spanB (G33.checked g13_12 l13_12) 1408 128 = true := by decide +kernel

theorem s13_12_1536 : G33.spanB (G33.checked g13_12 l13_12) 1536 128 = true := by decide +kernel

theorem e13_12 : ∀ j, j < 1664 → G33.checked g13_12 l13_12 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s13_12_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s13_12_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s13_12_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s13_12_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s13_12_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s13_12_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s13_12_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s13_12_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s13_12_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s13_12_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s13_12_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s13_12_1408 (by omega) (by omega)
  exact G33.readSpan s13_12_1536 (by omega) (by omega)

theorem shut13_12 : G33.Shut 11 (13, 12) :=
  G33.finish (G33.packCert g13_12 a13_12 e13_12) (by
    intro t ht
    simp [l13_12] at ht)

def g13_13 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 36777329870⟩,
  ⟨37, 31, 10, 68766995050⟩,
  ⟨61, 11, 9, 288618383766719267⟩,
  ⟨61, 50, 9, 1193457612507842957⟩,
  ⟨73, 27, 9, 5368146953049295984401⟩,
  ⟨73, 46, 9, 1256724517122068481097⟩,
  ⟨97, 22, 9, 32090653283933203044476453891⟩,
  ⟨97, 75, 9, 50373750854901302928747594337⟩,
  ⟨109, 33, 8, 297267572869758349733689570311794⟩,
  ⟨109, 76, 8, 96351141808699941631406766622232⟩,
  ⟨157, 28, 8, 1439584970372340697326680165250308280678257546⟩,
  ⟨157, 129, 8, 23577898658192290303371751937575595535014934064⟩,
  ⟨181, 19, 8, 59866189920104150122531924414235871518728745258090816⟩,
  ⟨181, 162, 8, 503423014414298073017204255576087166807972859082702896⟩,
  ⟨193, 81, 8, 6811176506374782928637776781975183337634960630330212155426⟩,
  ⟨193, 112, 8, 2208493821236216854274588704261555292904927079074136657924⟩]

def l13_13 : List (Nat × Nat) := []

theorem a13_13 : (g13_13).all (G33.approved 13 13 11) = true := by decide +kernel

theorem s13_13_0 : G33.spanB (G33.checked g13_13 l13_13) 0 128 = true := by decide +kernel

theorem s13_13_128 : G33.spanB (G33.checked g13_13 l13_13) 128 128 = true := by decide +kernel

theorem s13_13_256 : G33.spanB (G33.checked g13_13 l13_13) 256 128 = true := by decide +kernel

theorem s13_13_384 : G33.spanB (G33.checked g13_13 l13_13) 384 128 = true := by decide +kernel

theorem s13_13_512 : G33.spanB (G33.checked g13_13 l13_13) 512 128 = true := by decide +kernel

theorem s13_13_640 : G33.spanB (G33.checked g13_13 l13_13) 640 128 = true := by decide +kernel

theorem s13_13_768 : G33.spanB (G33.checked g13_13 l13_13) 768 128 = true := by decide +kernel

theorem s13_13_896 : G33.spanB (G33.checked g13_13 l13_13) 896 128 = true := by decide +kernel

theorem s13_13_1024 : G33.spanB (G33.checked g13_13 l13_13) 1024 128 = true := by decide +kernel

theorem s13_13_1152 : G33.spanB (G33.checked g13_13 l13_13) 1152 128 = true := by decide +kernel

theorem s13_13_1280 : G33.spanB (G33.checked g13_13 l13_13) 1280 128 = true := by decide +kernel

theorem s13_13_1408 : G33.spanB (G33.checked g13_13 l13_13) 1408 128 = true := by decide +kernel

theorem s13_13_1536 : G33.spanB (G33.checked g13_13 l13_13) 1536 128 = true := by decide +kernel

theorem e13_13 : ∀ j, j < 1664 → G33.checked g13_13 l13_13 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s13_13_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s13_13_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s13_13_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s13_13_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s13_13_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s13_13_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s13_13_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s13_13_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s13_13_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s13_13_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s13_13_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s13_13_1408 (by omega) (by omega)
  exact G33.readSpan s13_13_1536 (by omega) (by omega)

theorem shut13_13 : G33.Shut 11 (13, 13) :=
  G33.finish (G33.packCert g13_13 a13_13 e13_13) (by
    intro t ht
    simp [l13_13] at ht)

def g14_0 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 19891106433⟩,
  ⟨37, 31, 10, 19891106433⟩,
  ⟨61, 11, 9, 75278037629529392⟩,
  ⟨61, 50, 9, 75278037629529392⟩,
  ⟨73, 27, 9, 7831382018530307214948⟩,
  ⟨73, 46, 9, 7831382018530307214948⟩,
  ⟨97, 22, 9, 20440678486120149003908060548⟩,
  ⟨97, 75, 9, 20440678486120149003908060548⟩,
  ⟨109, 33, 8, 447813113775751045174121944125826⟩,
  ⟨109, 76, 8, 447813113775751045174121944125826⟩,
  ⟨157, 28, 8, 84943676130053509047824630074375896013963094281⟩,
  ⟨157, 129, 8, 84943676130053509047824630074375896013963094281⟩,
  ⟨181, 19, 8, 1704887018450613668933624926059640057052125476261363968⟩,
  ⟨181, 162, 8, 1704887018450613668933624926059640057052125476261363968⟩,
  ⟨193, 81, 8, 7478581233631370002326867529672628725363839248319834792077⟩,
  ⟨193, 112, 8, 7478581233631370002326867529672628725363839248319834792077⟩,
  ⟨229, 107, 7, 466331159539067533399650385444155388852941954176055151704733950937936⟩,
  ⟨229, 122, 7, 466331159539067533399650385444155388852941954176055151704733950937936⟩,
  ⟨241, 64, 7, 2049818806513448763590748316250294551896494976860347229195936488150536552⟩,
  ⟨241, 177, 7, 2049818806513448763590748316250294551896494976860347229195936488150536552⟩]

def l14_0 : List (Nat × Nat) := [(21343, 13307)]

theorem a14_0 : (g14_0).all (G33.approved 14 0 11) = true := by decide +kernel

theorem s14_0_0 : G33.spanB (G33.checked g14_0 l14_0) 0 128 = true := by decide +kernel

theorem s14_0_128 : G33.spanB (G33.checked g14_0 l14_0) 128 128 = true := by decide +kernel

theorem s14_0_256 : G33.spanB (G33.checked g14_0 l14_0) 256 128 = true := by decide +kernel

theorem s14_0_384 : G33.spanB (G33.checked g14_0 l14_0) 384 128 = true := by decide +kernel

theorem s14_0_512 : G33.spanB (G33.checked g14_0 l14_0) 512 128 = true := by decide +kernel

theorem s14_0_640 : G33.spanB (G33.checked g14_0 l14_0) 640 128 = true := by decide +kernel

theorem s14_0_768 : G33.spanB (G33.checked g14_0 l14_0) 768 128 = true := by decide +kernel

theorem s14_0_896 : G33.spanB (G33.checked g14_0 l14_0) 896 128 = true := by decide +kernel

theorem s14_0_1024 : G33.spanB (G33.checked g14_0 l14_0) 1024 128 = true := by decide +kernel

theorem s14_0_1152 : G33.spanB (G33.checked g14_0 l14_0) 1152 128 = true := by decide +kernel

theorem s14_0_1280 : G33.spanB (G33.checked g14_0 l14_0) 1280 128 = true := by decide +kernel

theorem s14_0_1408 : G33.spanB (G33.checked g14_0 l14_0) 1408 128 = true := by decide +kernel

theorem s14_0_1536 : G33.spanB (G33.checked g14_0 l14_0) 1536 128 = true := by decide +kernel

theorem e14_0 : ∀ j, j < 1664 → G33.checked g14_0 l14_0 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s14_0_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s14_0_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s14_0_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s14_0_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s14_0_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s14_0_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s14_0_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s14_0_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s14_0_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s14_0_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s14_0_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s14_0_1408 (by omega) (by omega)
  exact G33.readSpan s14_0_1536 (by omega) (by omega)

theorem shut14_0 : G33.Shut 11 (14, 0) :=
  G33.finish (G33.packCert g14_0 a14_0 e14_0) (by
    intro t ht
    simp only [l14_0, List.mem_cons, List.mem_nil_iff, or_false] at ht
    subst ht
    · unfold G33.Costs; exact ⟨574, 0, by norm_num, by norm_num⟩)

def g14_1 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 123621212740⟩,
  ⟨37, 31, 10, 6189514833⟩,
  ⟨61, 11, 9, 156662828856512512⟩,
  ⟨61, 50, 9, 2657387869636897⟩,
  ⟨73, 27, 9, 8875507814470579791106⟩,
  ⟨73, 46, 9, 2960003311336788919024⟩,
  ⟨97, 22, 9, 91803207086048836858889118804⟩,
  ⟨97, 75, 9, 79385334689752081963403720601⟩,
  ⟨109, 33, 8, 71052305476728445900742673697280⟩,
  ⟨109, 76, 8, 182543594197622043440820194031671⟩,
  ⟨157, 28, 8, 116612002691435887632469696966771805399630351220⟩,
  ⟨157, 129, 8, 23675519729265248195728420868109047428322173405⟩,
  ⟨181, 19, 8, 2179494439003723204194438719217159982981925425928249656⟩,
  ⟨181, 162, 8, 22507126359227935803102549485467240227159561698676801⟩,
  ⟨193, 81, 8, 1582720688515721643227504134438648562457355714555187072014⟩,
  ⟨193, 112, 8, 7380944566388045136296417004489605161862061729214756391341⟩,
  ⟨229, 107, 7, 543911933401808219047349739994854862218056653614315351290186757081415⟩,
  ⟨229, 122, 7, 331004973792696986262124951196634486463541406175172497916023150818441⟩,
  ⟨241, 64, 7, 1993075354658632748737349404319581458903283956666877789893187738429292738⟩]

def l14_1 : List (Nat × Nat) := []

theorem a14_1 : (g14_1).all (G33.approved 14 1 11) = true := by decide +kernel

theorem s14_1_0 : G33.spanB (G33.checked g14_1 l14_1) 0 128 = true := by decide +kernel

theorem s14_1_128 : G33.spanB (G33.checked g14_1 l14_1) 128 128 = true := by decide +kernel

theorem s14_1_256 : G33.spanB (G33.checked g14_1 l14_1) 256 128 = true := by decide +kernel

theorem s14_1_384 : G33.spanB (G33.checked g14_1 l14_1) 384 128 = true := by decide +kernel

theorem s14_1_512 : G33.spanB (G33.checked g14_1 l14_1) 512 128 = true := by decide +kernel

theorem s14_1_640 : G33.spanB (G33.checked g14_1 l14_1) 640 128 = true := by decide +kernel

theorem s14_1_768 : G33.spanB (G33.checked g14_1 l14_1) 768 128 = true := by decide +kernel

theorem s14_1_896 : G33.spanB (G33.checked g14_1 l14_1) 896 128 = true := by decide +kernel

theorem s14_1_1024 : G33.spanB (G33.checked g14_1 l14_1) 1024 128 = true := by decide +kernel

theorem s14_1_1152 : G33.spanB (G33.checked g14_1 l14_1) 1152 128 = true := by decide +kernel

theorem s14_1_1280 : G33.spanB (G33.checked g14_1 l14_1) 1280 128 = true := by decide +kernel

theorem s14_1_1408 : G33.spanB (G33.checked g14_1 l14_1) 1408 128 = true := by decide +kernel

theorem s14_1_1536 : G33.spanB (G33.checked g14_1 l14_1) 1536 128 = true := by decide +kernel

theorem e14_1 : ∀ j, j < 1664 → G33.checked g14_1 l14_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s14_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s14_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s14_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s14_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s14_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s14_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s14_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s14_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s14_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s14_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s14_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s14_1_1408 (by omega) (by omega)
  exact G33.readSpan s14_1_1536 (by omega) (by omega)

theorem shut14_1 : G33.Shut 11 (14, 1) :=
  G33.finish (G33.packCert g14_1 a14_1 e14_1) (by
    intro t ht
    simp [l14_1] at ht)

def g14_2 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 90415661193⟩,
  ⟨37, 31, 10, 112495597832⟩,
  ⟨61, 11, 9, 563468302961936⟩,
  ⟨61, 50, 9, 1193457612507842957⟩,
  ⟨73, 27, 9, 8414237359592412046628⟩,
  ⟨73, 46, 9, 355268182360602264800⟩,
  ⟨97, 22, 9, 24784922938697845911251543170⟩,
  ⟨97, 75, 9, 82703222778294630267965083657⟩,
  ⟨109, 33, 8, 276413441998823216785268488537662⟩,
  ⟨109, 76, 8, 289392024436859661586592447023136⟩,
  ⟨157, 28, 8, 92081356032988624942651039804139593374809743760⟩,
  ⟨157, 129, 8, 66814778479341241717239957080096506416845696394⟩,
  ⟨181, 19, 8, 627014211324032491538333712853604298280739326024443678⟩,
  ⟨181, 162, 8, 1948977116969256282463160348723271297142050534746888240⟩,
  ⟨193, 81, 8, 804219229072876273015455079499316728705421172555976819008⟩,
  ⟨193, 112, 8, 6669674757444445778198052142801018145118693867184112282142⟩,
  ⟨229, 107, 7, 608300834349915774677205455223220881204614774421714349111689238020891⟩,
  ⟨229, 122, 7, 10571605322312091032602418555300013989856626955423023646988934590632⟩,
  ⟨241, 64, 7, 1408640921127854697012129341047969683886667252882645120296371274663102752⟩]

def l14_2 : List (Nat × Nat) := []

theorem a14_2 : (g14_2).all (G33.approved 14 2 11) = true := by decide +kernel

theorem s14_2_0 : G33.spanB (G33.checked g14_2 l14_2) 0 128 = true := by decide +kernel

theorem s14_2_128 : G33.spanB (G33.checked g14_2 l14_2) 128 128 = true := by decide +kernel

theorem s14_2_256 : G33.spanB (G33.checked g14_2 l14_2) 256 128 = true := by decide +kernel

theorem s14_2_384 : G33.spanB (G33.checked g14_2 l14_2) 384 128 = true := by decide +kernel

theorem s14_2_512 : G33.spanB (G33.checked g14_2 l14_2) 512 128 = true := by decide +kernel

theorem s14_2_640 : G33.spanB (G33.checked g14_2 l14_2) 640 128 = true := by decide +kernel

theorem s14_2_768 : G33.spanB (G33.checked g14_2 l14_2) 768 128 = true := by decide +kernel

theorem s14_2_896 : G33.spanB (G33.checked g14_2 l14_2) 896 128 = true := by decide +kernel

theorem s14_2_1024 : G33.spanB (G33.checked g14_2 l14_2) 1024 128 = true := by decide +kernel

theorem s14_2_1152 : G33.spanB (G33.checked g14_2 l14_2) 1152 128 = true := by decide +kernel

theorem s14_2_1280 : G33.spanB (G33.checked g14_2 l14_2) 1280 128 = true := by decide +kernel

theorem s14_2_1408 : G33.spanB (G33.checked g14_2 l14_2) 1408 128 = true := by decide +kernel

theorem s14_2_1536 : G33.spanB (G33.checked g14_2 l14_2) 1536 128 = true := by decide +kernel

theorem e14_2 : ∀ j, j < 1664 → G33.checked g14_2 l14_2 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s14_2_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s14_2_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s14_2_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s14_2_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s14_2_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s14_2_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s14_2_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s14_2_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s14_2_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s14_2_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s14_2_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s14_2_1408 (by omega) (by omega)
  exact G33.readSpan s14_2_1536 (by omega) (by omega)

theorem shut14_2 : G33.Shut 11 (14, 2) :=
  G33.finish (G33.packCert g14_2 a14_2 e14_2) (by
    intro t ht
    simp [l14_2] at ht)

def g14_3 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 77319957208⟩,
  ⟨37, 31, 10, 51666259040⟩,
  ⟨61, 11, 9, 229108037791757344⟩,
  ⟨61, 50, 9, 1312208762290969896⟩,
  ⟨73, 27, 9, 8047464833799917815169⟩,
  ⟨73, 46, 9, 8860788656999711883298⟩,
  ⟨97, 22, 9, 3880077524239547239233259908⟩,
  ⟨97, 75, 9, 124807103836035010787583079379⟩,
  ⟨109, 33, 8, 204211217647823240795691923567627⟩,
  ⟨109, 76, 8, 83051777655338168035330327123236⟩,
  ⟨157, 28, 8, 91399083060172274306631395310571152585934390785⟩,
  ⟨157, 129, 8, 13592991575306041339354076717518345069799809282⟩,
  ⟨181, 19, 8, 193278478178331054759056252208898764949811171690587181⟩,
  ⟨181, 162, 8, 817881584254918839478076315015198320519072300111432454⟩,
  ⟨193, 81, 8, 2767210364333881292417140506874658624354834343935264961889⟩,
  ⟨193, 112, 8, 796919756826097194531656347980416107756319629446214688052⟩,
  ⟨229, 107, 7, 691719783759900277471870370153176317363625580328037477726459944766213⟩,
  ⟨229, 122, 7, 651149748268955998839176288432577947734950835225742419127159849231266⟩,
  ⟨241, 64, 7, 58725675280886533169081068969964197118214764385067579568865903190474772⟩]

def l14_3 : List (Nat × Nat) := []

theorem a14_3 : (g14_3).all (G33.approved 14 3 11) = true := by decide +kernel

theorem s14_3_0 : G33.spanB (G33.checked g14_3 l14_3) 0 128 = true := by decide +kernel

theorem s14_3_128 : G33.spanB (G33.checked g14_3 l14_3) 128 128 = true := by decide +kernel

theorem s14_3_256 : G33.spanB (G33.checked g14_3 l14_3) 256 128 = true := by decide +kernel

theorem s14_3_384 : G33.spanB (G33.checked g14_3 l14_3) 384 128 = true := by decide +kernel

theorem s14_3_512 : G33.spanB (G33.checked g14_3 l14_3) 512 128 = true := by decide +kernel

theorem s14_3_640 : G33.spanB (G33.checked g14_3 l14_3) 640 128 = true := by decide +kernel

theorem s14_3_768 : G33.spanB (G33.checked g14_3 l14_3) 768 128 = true := by decide +kernel

theorem s14_3_896 : G33.spanB (G33.checked g14_3 l14_3) 896 128 = true := by decide +kernel

theorem s14_3_1024 : G33.spanB (G33.checked g14_3 l14_3) 1024 128 = true := by decide +kernel

theorem s14_3_1152 : G33.spanB (G33.checked g14_3 l14_3) 1152 128 = true := by decide +kernel

theorem s14_3_1280 : G33.spanB (G33.checked g14_3 l14_3) 1280 128 = true := by decide +kernel

theorem s14_3_1408 : G33.spanB (G33.checked g14_3 l14_3) 1408 128 = true := by decide +kernel

theorem s14_3_1536 : G33.spanB (G33.checked g14_3 l14_3) 1536 128 = true := by decide +kernel

theorem e14_3 : ∀ j, j < 1664 → G33.checked g14_3 l14_3 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s14_3_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s14_3_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s14_3_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s14_3_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s14_3_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s14_3_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s14_3_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s14_3_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s14_3_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s14_3_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s14_3_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s14_3_1408 (by omega) (by omega)
  exact G33.readSpan s14_3_1536 (by omega) (by omega)

theorem shut14_3 : G33.Shut 11 (14, 3) :=
  G33.finish (G33.packCert g14_3 a14_3 e14_3) (by
    intro t ht
    simp [l14_3] at ht)

def g14_4 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 9848526983⟩,
  ⟨37, 31, 10, 43420090939⟩,
  ⟨61, 11, 9, 82190738863137793⟩,
  ⟨61, 50, 9, 1160259719500677144⟩,
  ⟨73, 27, 9, 1192342709014253619257⟩,
  ⟨73, 46, 9, 5710465953238689752233⟩,
  ⟨97, 22, 9, 11663419868496300269275219434⟩,
  ⟨97, 75, 9, 31014698012442837261041685666⟩,
  ⟨109, 33, 8, 81867544214124593263320411220676⟩,
  ⟨109, 76, 8, 250539849349475083259616227119616⟩,
  ⟨157, 28, 8, 94222265252988750906292634897054978858224243304⟩,
  ⟨157, 129, 8, 547849892942427098039444807881941350937497603⟩,
  ⟨181, 19, 8, 1245814340686705497697589136049515344814257569184874516⟩,
  ⟨181, 162, 8, 2032213830686732935622787376674034001235587488203215440⟩,
  ⟨193, 81, 8, 865191853125358718720332845658273369979214237774643019068⟩,
  ⟨193, 112, 8, 5497257577787814028252494274912631647976125861124925390861⟩,
  ⟨229, 107, 7, 94998317211938514321145607129288124593730455781702266288251519158709⟩]

def l14_4 : List (Nat × Nat) := []

theorem a14_4 : (g14_4).all (G33.approved 14 4 11) = true := by decide +kernel

theorem s14_4_0 : G33.spanB (G33.checked g14_4 l14_4) 0 128 = true := by decide +kernel

theorem s14_4_128 : G33.spanB (G33.checked g14_4 l14_4) 128 128 = true := by decide +kernel

theorem s14_4_256 : G33.spanB (G33.checked g14_4 l14_4) 256 128 = true := by decide +kernel

theorem s14_4_384 : G33.spanB (G33.checked g14_4 l14_4) 384 128 = true := by decide +kernel

theorem s14_4_512 : G33.spanB (G33.checked g14_4 l14_4) 512 128 = true := by decide +kernel

theorem s14_4_640 : G33.spanB (G33.checked g14_4 l14_4) 640 128 = true := by decide +kernel

theorem s14_4_768 : G33.spanB (G33.checked g14_4 l14_4) 768 128 = true := by decide +kernel

theorem s14_4_896 : G33.spanB (G33.checked g14_4 l14_4) 896 128 = true := by decide +kernel

theorem s14_4_1024 : G33.spanB (G33.checked g14_4 l14_4) 1024 128 = true := by decide +kernel

theorem s14_4_1152 : G33.spanB (G33.checked g14_4 l14_4) 1152 128 = true := by decide +kernel

theorem s14_4_1280 : G33.spanB (G33.checked g14_4 l14_4) 1280 128 = true := by decide +kernel

theorem s14_4_1408 : G33.spanB (G33.checked g14_4 l14_4) 1408 128 = true := by decide +kernel

theorem s14_4_1536 : G33.spanB (G33.checked g14_4 l14_4) 1536 128 = true := by decide +kernel

theorem e14_4 : ∀ j, j < 1664 → G33.checked g14_4 l14_4 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s14_4_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s14_4_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s14_4_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s14_4_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s14_4_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s14_4_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s14_4_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s14_4_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s14_4_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s14_4_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s14_4_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s14_4_1408 (by omega) (by omega)
  exact G33.readSpan s14_4_1536 (by omega) (by omega)

theorem shut14_4 : G33.Shut 11 (14, 4) :=
  G33.finish (G33.packCert g14_4 a14_4 e14_4) (by
    intro t ht
    simp [l14_4] at ht)

def g14_5 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 13043770690⟩,
  ⟨37, 31, 10, 996165284⟩,
  ⟨61, 11, 9, 892847448017338947⟩,
  ⟨61, 50, 9, 669374406688763217⟩,
  ⟨73, 27, 9, 4209976859513008951333⟩,
  ⟨73, 46, 9, 38066720688013438224⟩,
  ⟨97, 22, 9, 1407690537185491805625159889⟩,
  ⟨97, 75, 9, 75573892214834200191837556003⟩,
  ⟨109, 33, 8, 270488834809631834163268087287172⟩,
  ⟨109, 76, 8, 103005873014161969412406165913864⟩,
  ⟨157, 28, 8, 2991492519301274278415580819357284378662822080⟩,
  ⟨157, 129, 8, 31817634521110829614450408412600515248522403906⟩,
  ⟨181, 19, 8, 2698797794019514690363029343456484925206068493218089172⟩,
  ⟨181, 162, 8, 395657909170431588809173223572044970816381333820147922⟩,
  ⟨193, 81, 8, 1209272911564747753401781541896854638298145213629405167761⟩,
  ⟨193, 112, 8, 6423122731881392399074541863562251672266461538075624884868⟩,
  ⟨229, 107, 7, 67537351071873675108216951579440985108189736619268668200671389207200⟩,
  ⟨229, 122, 7, 500625231650591763971682474600850708138492313443919506964492536561680⟩]

def l14_5 : List (Nat × Nat) := []

theorem a14_5 : (g14_5).all (G33.approved 14 5 11) = true := by decide +kernel

theorem s14_5_0 : G33.spanB (G33.checked g14_5 l14_5) 0 128 = true := by decide +kernel

theorem s14_5_128 : G33.spanB (G33.checked g14_5 l14_5) 128 128 = true := by decide +kernel

theorem s14_5_256 : G33.spanB (G33.checked g14_5 l14_5) 256 128 = true := by decide +kernel

theorem s14_5_384 : G33.spanB (G33.checked g14_5 l14_5) 384 128 = true := by decide +kernel

theorem s14_5_512 : G33.spanB (G33.checked g14_5 l14_5) 512 128 = true := by decide +kernel

theorem s14_5_640 : G33.spanB (G33.checked g14_5 l14_5) 640 128 = true := by decide +kernel

theorem s14_5_768 : G33.spanB (G33.checked g14_5 l14_5) 768 128 = true := by decide +kernel

theorem s14_5_896 : G33.spanB (G33.checked g14_5 l14_5) 896 128 = true := by decide +kernel

theorem s14_5_1024 : G33.spanB (G33.checked g14_5 l14_5) 1024 128 = true := by decide +kernel

theorem s14_5_1152 : G33.spanB (G33.checked g14_5 l14_5) 1152 128 = true := by decide +kernel

theorem s14_5_1280 : G33.spanB (G33.checked g14_5 l14_5) 1280 128 = true := by decide +kernel

theorem s14_5_1408 : G33.spanB (G33.checked g14_5 l14_5) 1408 128 = true := by decide +kernel

theorem s14_5_1536 : G33.spanB (G33.checked g14_5 l14_5) 1536 128 = true := by decide +kernel

theorem e14_5 : ∀ j, j < 1664 → G33.checked g14_5 l14_5 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s14_5_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s14_5_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s14_5_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s14_5_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s14_5_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s14_5_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s14_5_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s14_5_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s14_5_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s14_5_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s14_5_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s14_5_1408 (by omega) (by omega)
  exact G33.readSpan s14_5_1536 (by omega) (by omega)

theorem shut14_5 : G33.Shut 11 (14, 5) :=
  G33.finish (G33.packCert g14_5 a14_5 e14_5) (by
    intro t ht
    simp [l14_5] at ht)

def g14_6 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 52078859674⟩,
  ⟨37, 31, 10, 38836324496⟩,
  ⟨61, 11, 9, 373253923845827346⟩,
  ⟨61, 50, 9, 1000934938590421703⟩,
  ⟨73, 27, 9, 2728316738730371187913⟩,
  ⟨73, 46, 9, 4727213260444483524768⟩,
  ⟨97, 22, 9, 43511998684271588259557345938⟩,
  ⟨97, 75, 9, 20631850488791403607442564644⟩,
  ⟨109, 33, 8, 397979161447889630890724368319836⟩,
  ⟨109, 76, 8, 292595148110175388870228618290193⟩,
  ⟨157, 28, 8, 127565984992402549878171801575978043229512370436⟩,
  ⟨157, 129, 8, 4317068197956019883187370582238211855790708800⟩,
  ⟨181, 19, 8, 503423014414298073017204255576087166807972859082702896⟩,
  ⟨181, 162, 8, 1797401528421415455153887561665167144537155215168659720⟩,
  ⟨193, 81, 8, 501893122701326454585189632716867539750576317621450633554⟩,
  ⟨193, 112, 8, 3163271484009365306446924230304209830292824460343594213024⟩,
  ⟨229, 107, 7, 62347654216266629043363756076642908819792553792071677658599644333578⟩,
  ⟨229, 122, 7, 118179134981539557608903691904734107556425048625474145611139488304686⟩]

def l14_6 : List (Nat × Nat) := []

theorem a14_6 : (g14_6).all (G33.approved 14 6 11) = true := by decide +kernel

theorem s14_6_0 : G33.spanB (G33.checked g14_6 l14_6) 0 128 = true := by decide +kernel

theorem s14_6_128 : G33.spanB (G33.checked g14_6 l14_6) 128 128 = true := by decide +kernel

theorem s14_6_256 : G33.spanB (G33.checked g14_6 l14_6) 256 128 = true := by decide +kernel

theorem s14_6_384 : G33.spanB (G33.checked g14_6 l14_6) 384 128 = true := by decide +kernel

theorem s14_6_512 : G33.spanB (G33.checked g14_6 l14_6) 512 128 = true := by decide +kernel

theorem s14_6_640 : G33.spanB (G33.checked g14_6 l14_6) 640 128 = true := by decide +kernel

theorem s14_6_768 : G33.spanB (G33.checked g14_6 l14_6) 768 128 = true := by decide +kernel

theorem s14_6_896 : G33.spanB (G33.checked g14_6 l14_6) 896 128 = true := by decide +kernel

theorem s14_6_1024 : G33.spanB (G33.checked g14_6 l14_6) 1024 128 = true := by decide +kernel

theorem s14_6_1152 : G33.spanB (G33.checked g14_6 l14_6) 1152 128 = true := by decide +kernel

theorem s14_6_1280 : G33.spanB (G33.checked g14_6 l14_6) 1280 128 = true := by decide +kernel

theorem s14_6_1408 : G33.spanB (G33.checked g14_6 l14_6) 1408 128 = true := by decide +kernel

theorem s14_6_1536 : G33.spanB (G33.checked g14_6 l14_6) 1536 128 = true := by decide +kernel

theorem e14_6 : ∀ j, j < 1664 → G33.checked g14_6 l14_6 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s14_6_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s14_6_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s14_6_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s14_6_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s14_6_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s14_6_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s14_6_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s14_6_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s14_6_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s14_6_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s14_6_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s14_6_1408 (by omega) (by omega)
  exact G33.readSpan s14_6_1536 (by omega) (by omega)

theorem shut14_6 : G33.Shut 11 (14, 6) :=
  G33.finish (G33.packCert g14_6 a14_6 e14_6) (by
    intro t ht
    simp [l14_6] at ht)

end QEG
