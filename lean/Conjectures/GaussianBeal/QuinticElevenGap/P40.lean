import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 27+24i, 27+25i, 28+0i, 28+1i, 28+2i, 28+3i, 28+4i, 28+5i, 28+6i, 28+7i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g27_24 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 1393975625⟩,
  ⟨37, 31, 10, 64961474661⟩,
  ⟨61, 11, 9, 229108037791757344⟩,
  ⟨61, 50, 9, 38299706551699844⟩,
  ⟨73, 27, 9, 4429236336294633690828⟩,
  ⟨73, 46, 9, 215192750293779493250⟩,
  ⟨97, 22, 9, 13661774442040416696836605057⟩,
  ⟨97, 75, 9, 28359098631189663360118506112⟩,
  ⟨109, 33, 8, 418649968486022692532834208370786⟩,
  ⟨109, 76, 8, 203040119791100419818609037750665⟩,
  ⟨157, 28, 8, 1918077983876370129255814423168032728368162384⟩,
  ⟨157, 129, 8, 115646868404830872983448166084778389853463511178⟩,
  ⟨181, 19, 8, 297892224377877365782636171597641836014993507527603338⟩,
  ⟨181, 162, 8, 1565468859365490920407620876496074161536594313602553989⟩,
  ⟨193, 81, 8, 1823685852980184039282742025068184944608593948897349656592⟩,
  ⟨193, 112, 8, 10005233026723910256037644117493686512689491044643638632865⟩,
  ⟨229, 107, 7, 10786386548609643424964226250674818635788894265936495025013611657840⟩]

def l27_24 : List (Nat × Nat) := []

theorem a27_24 : (g27_24).all (G33.approved 27 24 11) = true := by decide +kernel

theorem s27_24_0 : G33.spanB (G33.checked g27_24 l27_24) 0 128 = true := by decide +kernel

theorem s27_24_128 : G33.spanB (G33.checked g27_24 l27_24) 128 128 = true := by decide +kernel

theorem s27_24_256 : G33.spanB (G33.checked g27_24 l27_24) 256 128 = true := by decide +kernel

theorem s27_24_384 : G33.spanB (G33.checked g27_24 l27_24) 384 128 = true := by decide +kernel

theorem s27_24_512 : G33.spanB (G33.checked g27_24 l27_24) 512 128 = true := by decide +kernel

theorem s27_24_640 : G33.spanB (G33.checked g27_24 l27_24) 640 128 = true := by decide +kernel

theorem s27_24_768 : G33.spanB (G33.checked g27_24 l27_24) 768 128 = true := by decide +kernel

theorem s27_24_896 : G33.spanB (G33.checked g27_24 l27_24) 896 128 = true := by decide +kernel

theorem s27_24_1024 : G33.spanB (G33.checked g27_24 l27_24) 1024 128 = true := by decide +kernel

theorem s27_24_1152 : G33.spanB (G33.checked g27_24 l27_24) 1152 128 = true := by decide +kernel

theorem s27_24_1280 : G33.spanB (G33.checked g27_24 l27_24) 1280 128 = true := by decide +kernel

theorem s27_24_1408 : G33.spanB (G33.checked g27_24 l27_24) 1408 128 = true := by decide +kernel

theorem s27_24_1536 : G33.spanB (G33.checked g27_24 l27_24) 1536 128 = true := by decide +kernel

theorem e27_24 : ∀ j, j < 1664 → G33.checked g27_24 l27_24 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s27_24_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s27_24_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s27_24_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s27_24_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s27_24_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s27_24_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s27_24_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s27_24_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s27_24_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s27_24_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s27_24_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s27_24_1408 (by omega) (by omega)
  exact G33.readSpan s27_24_1536 (by omega) (by omega)

theorem shut27_24 : G33.Shut 11 (27, 24) :=
  G33.finish (G33.packCert g27_24 a27_24 e27_24) (by
    intro t ht
    simp [l27_24] at ht)

def g27_25 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 10742514593⟩,
  ⟨37, 31, 10, 46006609920⟩,
  ⟨61, 11, 9, 82190738863137793⟩,
  ⟨61, 50, 9, 703134456154546388⟩,
  ⟨73, 27, 9, 3394617775697303962242⟩,
  ⟨73, 46, 9, 7638467513223500274515⟩,
  ⟨97, 22, 9, 108479940831253760641556534928⟩,
  ⟨97, 75, 9, 61987166462953948351398789252⟩,
  ⟨109, 33, 8, 123608119730747906220096810254536⟩,
  ⟨109, 76, 8, 93274004336369293244742506709192⟩,
  ⟨157, 28, 8, 37471040548731986876418391138911669952079201009⟩,
  ⟨157, 129, 8, 2751968654190298058956723124620264363826532409⟩,
  ⟨181, 19, 8, 1641958194210281611418570084624750604671535269286251618⟩,
  ⟨181, 162, 8, 964147163972607382523551841860551337029334153500308649⟩,
  ⟨193, 81, 8, 858209619129711789234523272956767833506519932886344543717⟩,
  ⟨193, 112, 8, 5153803457675287447737321137112176257509481340622493240729⟩,
  ⟨229, 107, 7, 225249844535098168494849096879573151548167622488919926099825161980812⟩]

def l27_25 : List (Nat × Nat) := []

theorem a27_25 : (g27_25).all (G33.approved 27 25 11) = true := by decide +kernel

theorem s27_25_0 : G33.spanB (G33.checked g27_25 l27_25) 0 128 = true := by decide +kernel

theorem s27_25_128 : G33.spanB (G33.checked g27_25 l27_25) 128 128 = true := by decide +kernel

theorem s27_25_256 : G33.spanB (G33.checked g27_25 l27_25) 256 128 = true := by decide +kernel

theorem s27_25_384 : G33.spanB (G33.checked g27_25 l27_25) 384 128 = true := by decide +kernel

theorem s27_25_512 : G33.spanB (G33.checked g27_25 l27_25) 512 128 = true := by decide +kernel

theorem s27_25_640 : G33.spanB (G33.checked g27_25 l27_25) 640 128 = true := by decide +kernel

theorem s27_25_768 : G33.spanB (G33.checked g27_25 l27_25) 768 128 = true := by decide +kernel

theorem s27_25_896 : G33.spanB (G33.checked g27_25 l27_25) 896 128 = true := by decide +kernel

theorem s27_25_1024 : G33.spanB (G33.checked g27_25 l27_25) 1024 128 = true := by decide +kernel

theorem s27_25_1152 : G33.spanB (G33.checked g27_25 l27_25) 1152 128 = true := by decide +kernel

theorem s27_25_1280 : G33.spanB (G33.checked g27_25 l27_25) 1280 128 = true := by decide +kernel

theorem s27_25_1408 : G33.spanB (G33.checked g27_25 l27_25) 1408 128 = true := by decide +kernel

theorem s27_25_1536 : G33.spanB (G33.checked g27_25 l27_25) 1536 128 = true := by decide +kernel

theorem e27_25 : ∀ j, j < 1664 → G33.checked g27_25 l27_25 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s27_25_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s27_25_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s27_25_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s27_25_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s27_25_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s27_25_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s27_25_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s27_25_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s27_25_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s27_25_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s27_25_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s27_25_1408 (by omega) (by omega)
  exact G33.readSpan s27_25_1536 (by omega) (by omega)

theorem shut27_25 : G33.Shut 11 (27, 25) :=
  G33.finish (G33.packCert g27_25 a27_25 e27_25) (by
    intro t ht
    simp [l27_25] at ht)

def g28_0 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 92646592514⟩,
  ⟨37, 31, 10, 92646592514⟩,
  ⟨61, 11, 9, 1337717523566825613⟩,
  ⟨61, 50, 9, 1337717523566825613⟩,
  ⟨73, 27, 9, 4814652127975501103220⟩,
  ⟨73, 46, 9, 4814652127975501103220⟩,
  ⟨97, 22, 9, 99170617689733078878650162567⟩,
  ⟨97, 75, 9, 99170617689733078878650162567⟩,
  ⟨109, 33, 8, 163247189732901579739091899412482⟩,
  ⟨109, 76, 8, 163247189732901579739091899412482⟩,
  ⟨157, 28, 8, 171405937571804520844006007399288474281696502339⟩,
  ⟨157, 129, 8, 171405937571804520844006007399288474281696502339⟩,
  ⟨181, 19, 8, 110879936862629263717183030121928103345502406481183936⟩,
  ⟨181, 162, 8, 110879936862629263717183030121928103345502406481183936⟩,
  ⟨193, 81, 8, 6696485368473851703868100613309855019953996879962780049600⟩,
  ⟨193, 112, 8, 6696485368473851703868100613309855019953996879962780049600⟩,
  ⟨229, 107, 7, 34229273941417541010437875013068886331549743590904490770792097837652⟩,
  ⟨229, 122, 7, 34229273941417541010437875013068886331549743590904490770792097837652⟩]

def l28_0 : List (Nat × Nat) := []

theorem a28_0 : (g28_0).all (G33.approved 28 0 11) = true := by decide +kernel

theorem s28_0_0 : G33.spanB (G33.checked g28_0 l28_0) 0 128 = true := by decide +kernel

theorem s28_0_128 : G33.spanB (G33.checked g28_0 l28_0) 128 128 = true := by decide +kernel

theorem s28_0_256 : G33.spanB (G33.checked g28_0 l28_0) 256 128 = true := by decide +kernel

theorem s28_0_384 : G33.spanB (G33.checked g28_0 l28_0) 384 128 = true := by decide +kernel

theorem s28_0_512 : G33.spanB (G33.checked g28_0 l28_0) 512 128 = true := by decide +kernel

theorem s28_0_640 : G33.spanB (G33.checked g28_0 l28_0) 640 128 = true := by decide +kernel

theorem s28_0_768 : G33.spanB (G33.checked g28_0 l28_0) 768 128 = true := by decide +kernel

theorem s28_0_896 : G33.spanB (G33.checked g28_0 l28_0) 896 128 = true := by decide +kernel

theorem s28_0_1024 : G33.spanB (G33.checked g28_0 l28_0) 1024 128 = true := by decide +kernel

theorem s28_0_1152 : G33.spanB (G33.checked g28_0 l28_0) 1152 128 = true := by decide +kernel

theorem s28_0_1280 : G33.spanB (G33.checked g28_0 l28_0) 1280 128 = true := by decide +kernel

theorem s28_0_1408 : G33.spanB (G33.checked g28_0 l28_0) 1408 128 = true := by decide +kernel

theorem s28_0_1536 : G33.spanB (G33.checked g28_0 l28_0) 1536 128 = true := by decide +kernel

theorem e28_0 : ∀ j, j < 1664 → G33.checked g28_0 l28_0 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s28_0_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s28_0_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s28_0_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s28_0_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s28_0_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s28_0_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s28_0_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s28_0_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s28_0_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s28_0_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s28_0_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s28_0_1408 (by omega) (by omega)
  exact G33.readSpan s28_0_1536 (by omega) (by omega)

theorem shut28_0 : G33.Shut 11 (28, 0) :=
  G33.finish (G33.packCert g28_0 a28_0 e28_0) (by
    intro t ht
    simp [l28_0] at ht)

def g28_1 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 73358778790⟩,
  ⟨37, 31, 10, 9742504996⟩,
  ⟨61, 11, 9, 1229485310019217672⟩,
  ⟨61, 50, 9, 108475105466098852⟩,
  ⟨73, 27, 9, 3793690925656793210940⟩,
  ⟨73, 46, 9, 657538356078578828051⟩,
  ⟨97, 22, 9, 45187490644878707223118759939⟩,
  ⟨97, 75, 9, 22903857121004596615316605584⟩,
  ⟨109, 33, 8, 182690666163166435055457536868676⟩,
  ⟨109, 76, 8, 165609965215303046218118834755920⟩,
  ⟨157, 28, 8, 51382327640960987214045143356923483062908758537⟩,
  ⟨157, 129, 8, 150588593749234706698728043656433775603576029591⟩,
  ⟨181, 19, 8, 1700126005797885147025764994007280941141257028996170016⟩,
  ⟨181, 162, 8, 383529453437636107331999876918521381668900747275142192⟩,
  ⟨193, 81, 8, 3604431055693074207269334129938356347931145637975088833224⟩,
  ⟨193, 112, 8, 7949294010574167536357582301273723965318008118465440552760⟩]

def l28_1 : List (Nat × Nat) := []

theorem a28_1 : (g28_1).all (G33.approved 28 1 11) = true := by decide +kernel

theorem s28_1_0 : G33.spanB (G33.checked g28_1 l28_1) 0 128 = true := by decide +kernel

theorem s28_1_128 : G33.spanB (G33.checked g28_1 l28_1) 128 128 = true := by decide +kernel

theorem s28_1_256 : G33.spanB (G33.checked g28_1 l28_1) 256 128 = true := by decide +kernel

theorem s28_1_384 : G33.spanB (G33.checked g28_1 l28_1) 384 128 = true := by decide +kernel

theorem s28_1_512 : G33.spanB (G33.checked g28_1 l28_1) 512 128 = true := by decide +kernel

theorem s28_1_640 : G33.spanB (G33.checked g28_1 l28_1) 640 128 = true := by decide +kernel

theorem s28_1_768 : G33.spanB (G33.checked g28_1 l28_1) 768 128 = true := by decide +kernel

theorem s28_1_896 : G33.spanB (G33.checked g28_1 l28_1) 896 128 = true := by decide +kernel

theorem s28_1_1024 : G33.spanB (G33.checked g28_1 l28_1) 1024 128 = true := by decide +kernel

theorem s28_1_1152 : G33.spanB (G33.checked g28_1 l28_1) 1152 128 = true := by decide +kernel

theorem s28_1_1280 : G33.spanB (G33.checked g28_1 l28_1) 1280 128 = true := by decide +kernel

theorem s28_1_1408 : G33.spanB (G33.checked g28_1 l28_1) 1408 128 = true := by decide +kernel

theorem s28_1_1536 : G33.spanB (G33.checked g28_1 l28_1) 1536 128 = true := by decide +kernel

theorem e28_1 : ∀ j, j < 1664 → G33.checked g28_1 l28_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s28_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s28_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s28_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s28_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s28_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s28_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s28_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s28_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s28_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s28_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s28_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s28_1_1408 (by omega) (by omega)
  exact G33.readSpan s28_1_1536 (by omega) (by omega)

theorem shut28_1 : G33.Shut 11 (28, 1) :=
  G33.finish (G33.packCert g28_1 a28_1 e28_1) (by
    intro t ht
    simp [l28_1] at ht)

def g28_2 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 109003164194⟩,
  ⟨37, 31, 10, 40139601664⟩,
  ⟨61, 11, 9, 951009107527985⟩,
  ⟨61, 50, 9, 72058043671751936⟩,
  ⟨73, 27, 9, 7638467513223500274515⟩,
  ⟨73, 46, 9, 87929357781159085078⟩,
  ⟨97, 22, 9, 22418490548846215025273080376⟩,
  ⟨97, 75, 9, 28359098631189663360118506112⟩,
  ⟨109, 33, 8, 46933154005087037193667078863360⟩,
  ⟨109, 76, 8, 144536968535114454138942629995073⟩,
  ⟨157, 28, 8, 104708401716193878040304185780138787284675205866⟩,
  ⟨157, 129, 8, 94582535533885958144116809533468999156961253407⟩,
  ⟨181, 19, 8, 1584902295362757877618483939999803131719461637202543876⟩,
  ⟨181, 162, 8, 1550501241044121270893324381071000015156426768841185346⟩,
  ⟨193, 81, 8, 490487631144667847592451894111971483351017808234601203145⟩,
  ⟨193, 112, 8, 11189748600263523873091570292330454651697919943566253494280⟩,
  ⟨229, 107, 7, 6852206746528340846284445383659033681151348873775576728269425306377⟩]

def l28_2 : List (Nat × Nat) := []

theorem a28_2 : (g28_2).all (G33.approved 28 2 11) = true := by decide +kernel

theorem s28_2_0 : G33.spanB (G33.checked g28_2 l28_2) 0 128 = true := by decide +kernel

theorem s28_2_128 : G33.spanB (G33.checked g28_2 l28_2) 128 128 = true := by decide +kernel

theorem s28_2_256 : G33.spanB (G33.checked g28_2 l28_2) 256 128 = true := by decide +kernel

theorem s28_2_384 : G33.spanB (G33.checked g28_2 l28_2) 384 128 = true := by decide +kernel

theorem s28_2_512 : G33.spanB (G33.checked g28_2 l28_2) 512 128 = true := by decide +kernel

theorem s28_2_640 : G33.spanB (G33.checked g28_2 l28_2) 640 128 = true := by decide +kernel

theorem s28_2_768 : G33.spanB (G33.checked g28_2 l28_2) 768 128 = true := by decide +kernel

theorem s28_2_896 : G33.spanB (G33.checked g28_2 l28_2) 896 128 = true := by decide +kernel

theorem s28_2_1024 : G33.spanB (G33.checked g28_2 l28_2) 1024 128 = true := by decide +kernel

theorem s28_2_1152 : G33.spanB (G33.checked g28_2 l28_2) 1152 128 = true := by decide +kernel

theorem s28_2_1280 : G33.spanB (G33.checked g28_2 l28_2) 1280 128 = true := by decide +kernel

theorem s28_2_1408 : G33.spanB (G33.checked g28_2 l28_2) 1408 128 = true := by decide +kernel

theorem s28_2_1536 : G33.spanB (G33.checked g28_2 l28_2) 1536 128 = true := by decide +kernel

theorem e28_2 : ∀ j, j < 1664 → G33.checked g28_2 l28_2 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s28_2_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s28_2_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s28_2_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s28_2_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s28_2_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s28_2_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s28_2_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s28_2_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s28_2_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s28_2_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s28_2_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s28_2_1408 (by omega) (by omega)
  exact G33.readSpan s28_2_1536 (by omega) (by omega)

theorem shut28_2 : G33.Shut 11 (28, 2) :=
  G33.finish (G33.packCert g28_2 a28_2 e28_2) (by
    intro t ht
    simp [l28_2] at ht)

def g28_3 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 68766995050⟩,
  ⟨37, 31, 10, 99053997589⟩,
  ⟨61, 11, 9, 1455791217086302987⟩,
  ⟨61, 50, 9, 1752474268973154392⟩,
  ⟨73, 27, 9, 215192750293779493250⟩,
  ⟨73, 46, 9, 3579957647053561934384⟩,
  ⟨97, 22, 9, 1245755740652270699663333040⟩,
  ⟨97, 75, 9, 61987166462953948351398789252⟩,
  ⟨109, 33, 8, 14619146703561740464892956135684⟩,
  ⟨109, 76, 8, 11558696226195661618262321561913⟩,
  ⟨157, 28, 8, 2751968654190298058956723124620264363826532409⟩,
  ⟨157, 129, 8, 23305237660184675610889387409380218455604723749⟩,
  ⟨181, 19, 8, 815087113900808669885368699561313249892028171818978084⟩,
  ⟨181, 162, 8, 2682449610048085728150312426207310911075775347956416661⟩,
  ⟨193, 81, 8, 6755507680737548435172380720181937781496237725448768869794⟩,
  ⟨193, 112, 8, 8082002886470803547121043621421860540645525651833672712224⟩,
  ⟨229, 107, 7, 221261125939727842371273514976392224477928079072184081697911960799707⟩]

def l28_3 : List (Nat × Nat) := []

theorem a28_3 : (g28_3).all (G33.approved 28 3 11) = true := by decide +kernel

theorem s28_3_0 : G33.spanB (G33.checked g28_3 l28_3) 0 128 = true := by decide +kernel

theorem s28_3_128 : G33.spanB (G33.checked g28_3 l28_3) 128 128 = true := by decide +kernel

theorem s28_3_256 : G33.spanB (G33.checked g28_3 l28_3) 256 128 = true := by decide +kernel

theorem s28_3_384 : G33.spanB (G33.checked g28_3 l28_3) 384 128 = true := by decide +kernel

theorem s28_3_512 : G33.spanB (G33.checked g28_3 l28_3) 512 128 = true := by decide +kernel

theorem s28_3_640 : G33.spanB (G33.checked g28_3 l28_3) 640 128 = true := by decide +kernel

theorem s28_3_768 : G33.spanB (G33.checked g28_3 l28_3) 768 128 = true := by decide +kernel

theorem s28_3_896 : G33.spanB (G33.checked g28_3 l28_3) 896 128 = true := by decide +kernel

theorem s28_3_1024 : G33.spanB (G33.checked g28_3 l28_3) 1024 128 = true := by decide +kernel

theorem s28_3_1152 : G33.spanB (G33.checked g28_3 l28_3) 1152 128 = true := by decide +kernel

theorem s28_3_1280 : G33.spanB (G33.checked g28_3 l28_3) 1280 128 = true := by decide +kernel

theorem s28_3_1408 : G33.spanB (G33.checked g28_3 l28_3) 1408 128 = true := by decide +kernel

theorem s28_3_1536 : G33.spanB (G33.checked g28_3 l28_3) 1536 128 = true := by decide +kernel

theorem e28_3 : ∀ j, j < 1664 → G33.checked g28_3 l28_3 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s28_3_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s28_3_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s28_3_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s28_3_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s28_3_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s28_3_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s28_3_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s28_3_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s28_3_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s28_3_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s28_3_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s28_3_1408 (by omega) (by omega)
  exact G33.readSpan s28_3_1536 (by omega) (by omega)

theorem shut28_3 : G33.Shut 11 (28, 3) :=
  G33.finish (G33.packCert g28_3 a28_3 e28_3) (by
    intro t ht
    simp [l28_3] at ht)

def g28_4 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 38836324496⟩,
  ⟨37, 31, 10, 6648789004⟩,
  ⟨61, 11, 9, 226451025463193601⟩,
  ⟨61, 50, 9, 1373745221078200328⟩,
  ⟨73, 27, 9, 2068636702444840593927⟩,
  ⟨73, 46, 9, 5017531991240971229513⟩,
  ⟨97, 22, 9, 7583064110334916469439283667⟩,
  ⟨97, 75, 9, 2482094992818802343865876802⟩,
  ⟨109, 33, 8, 208081685603178895503005664149520⟩,
  ⟨109, 76, 8, 53727217064463888612655575110916⟩,
  ⟨157, 28, 8, 115646868404830872983448166084778389853463511178⟩,
  ⟨157, 129, 8, 124661799055870817995557045583525344538945436306⟩,
  ⟨181, 19, 8, 1356310057699442766838507228322282509197662717093749854⟩,
  ⟨181, 162, 8, 60808129254669842343521512656496508911682882443510627⟩,
  ⟨193, 81, 8, 9268925336241114564280411846173900039592697952037888872530⟩,
  ⟨193, 112, 8, 59052954849275801756840971563748900797098919514243400474⟩,
  ⟨229, 107, 7, 192998560010227821823303526920818918951246585136809947778537043957001⟩]

def l28_4 : List (Nat × Nat) := []

theorem a28_4 : (g28_4).all (G33.approved 28 4 11) = true := by decide +kernel

theorem s28_4_0 : G33.spanB (G33.checked g28_4 l28_4) 0 128 = true := by decide +kernel

theorem s28_4_128 : G33.spanB (G33.checked g28_4 l28_4) 128 128 = true := by decide +kernel

theorem s28_4_256 : G33.spanB (G33.checked g28_4 l28_4) 256 128 = true := by decide +kernel

theorem s28_4_384 : G33.spanB (G33.checked g28_4 l28_4) 384 128 = true := by decide +kernel

theorem s28_4_512 : G33.spanB (G33.checked g28_4 l28_4) 512 128 = true := by decide +kernel

theorem s28_4_640 : G33.spanB (G33.checked g28_4 l28_4) 640 128 = true := by decide +kernel

theorem s28_4_768 : G33.spanB (G33.checked g28_4 l28_4) 768 128 = true := by decide +kernel

theorem s28_4_896 : G33.spanB (G33.checked g28_4 l28_4) 896 128 = true := by decide +kernel

theorem s28_4_1024 : G33.spanB (G33.checked g28_4 l28_4) 1024 128 = true := by decide +kernel

theorem s28_4_1152 : G33.spanB (G33.checked g28_4 l28_4) 1152 128 = true := by decide +kernel

theorem s28_4_1280 : G33.spanB (G33.checked g28_4 l28_4) 1280 128 = true := by decide +kernel

theorem s28_4_1408 : G33.spanB (G33.checked g28_4 l28_4) 1408 128 = true := by decide +kernel

theorem s28_4_1536 : G33.spanB (G33.checked g28_4 l28_4) 1536 128 = true := by decide +kernel

theorem e28_4 : ∀ j, j < 1664 → G33.checked g28_4 l28_4 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s28_4_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s28_4_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s28_4_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s28_4_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s28_4_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s28_4_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s28_4_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s28_4_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s28_4_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s28_4_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s28_4_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s28_4_1408 (by omega) (by omega)
  exact G33.readSpan s28_4_1536 (by omega) (by omega)

theorem shut28_4 : G33.Shut 11 (28, 4) :=
  G33.finish (G33.packCert g28_4 a28_4 e28_4) (by
    intro t ht
    simp [l28_4] at ht)

def g28_5 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 996165284⟩,
  ⟨37, 31, 10, 17822688022⟩,
  ⟨61, 11, 9, 298751078958105122⟩,
  ⟨61, 50, 9, 288618383766719267⟩,
  ⟨73, 27, 9, 60571629494693054529⟩,
  ⟨73, 46, 9, 4983071160895038410896⟩,
  ⟨97, 22, 9, 69614881227398585202097788232⟩,
  ⟨97, 75, 9, 107866702104070013240786084138⟩,
  ⟨109, 33, 8, 336244874813032752188755113214258⟩,
  ⟨109, 76, 8, 324803369488570788625938003758084⟩,
  ⟨157, 28, 8, 12178625989780362815100609275566819750548549664⟩,
  ⟨157, 129, 8, 40026373914453883264181223530767422951972779905⟩,
  ⟨181, 19, 8, 1181222343964627519038317696283618805249520893348810800⟩,
  ⟨181, 162, 8, 1565468859365490920407620876496074161536594313602553989⟩,
  ⟨193, 81, 8, 3058930425181305775302469746936780819857099029052872416920⟩,
  ⟨193, 112, 8, 9709988527614225947550211776647866922985171082538433856833⟩,
  ⟨229, 107, 7, 27026134284436281312839819836705862092970322874016438547524907971880⟩,
  ⟨229, 122, 7, 17850641100039850303531372246594655985677760673299440707435862475266⟩]

def l28_5 : List (Nat × Nat) := []

theorem a28_5 : (g28_5).all (G33.approved 28 5 11) = true := by decide +kernel

theorem s28_5_0 : G33.spanB (G33.checked g28_5 l28_5) 0 128 = true := by decide +kernel

theorem s28_5_128 : G33.spanB (G33.checked g28_5 l28_5) 128 128 = true := by decide +kernel

theorem s28_5_256 : G33.spanB (G33.checked g28_5 l28_5) 256 128 = true := by decide +kernel

theorem s28_5_384 : G33.spanB (G33.checked g28_5 l28_5) 384 128 = true := by decide +kernel

theorem s28_5_512 : G33.spanB (G33.checked g28_5 l28_5) 512 128 = true := by decide +kernel

theorem s28_5_640 : G33.spanB (G33.checked g28_5 l28_5) 640 128 = true := by decide +kernel

theorem s28_5_768 : G33.spanB (G33.checked g28_5 l28_5) 768 128 = true := by decide +kernel

theorem s28_5_896 : G33.spanB (G33.checked g28_5 l28_5) 896 128 = true := by decide +kernel

theorem s28_5_1024 : G33.spanB (G33.checked g28_5 l28_5) 1024 128 = true := by decide +kernel

theorem s28_5_1152 : G33.spanB (G33.checked g28_5 l28_5) 1152 128 = true := by decide +kernel

theorem s28_5_1280 : G33.spanB (G33.checked g28_5 l28_5) 1280 128 = true := by decide +kernel

theorem s28_5_1408 : G33.spanB (G33.checked g28_5 l28_5) 1408 128 = true := by decide +kernel

theorem s28_5_1536 : G33.spanB (G33.checked g28_5 l28_5) 1536 128 = true := by decide +kernel

theorem e28_5 : ∀ j, j < 1664 → G33.checked g28_5 l28_5 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s28_5_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s28_5_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s28_5_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s28_5_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s28_5_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s28_5_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s28_5_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s28_5_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s28_5_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s28_5_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s28_5_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s28_5_1408 (by omega) (by omega)
  exact G33.readSpan s28_5_1536 (by omega) (by omega)

theorem shut28_5 : G33.Shut 11 (28, 5) :=
  G33.finish (G33.packCert g28_5 a28_5 e28_5) (by
    intro t ht
    simp [l28_5] at ht)

def g28_6 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 43420090939⟩,
  ⟨37, 31, 10, 10742514593⟩,
  ⟨61, 11, 9, 883277358914093651⟩,
  ⟨61, 50, 9, 955159924716972899⟩,
  ⟨73, 27, 9, 2405575522276334126092⟩,
  ⟨73, 46, 9, 609089407597419709724⟩,
  ⟨97, 22, 9, 19885357562818159289841123689⟩,
  ⟨97, 75, 9, 115219480978931831999397234234⟩,
  ⟨109, 33, 8, 83670597992894213152881155074425⟩,
  ⟨109, 76, 8, 174959542040213265832536644378660⟩,
  ⟨157, 28, 8, 20895802516615146698940338125480190613437690565⟩,
  ⟨157, 129, 8, 115609167266492756478052353559248697174685704330⟩,
  ⟨181, 19, 8, 317615300816154058805110950499013319367190954015748106⟩,
  ⟨181, 162, 8, 964147163972607382523551841860551337029334153500308649⟩,
  ⟨193, 81, 8, 1692392152110633498778711106202565119915729522739664478680⟩,
  ⟨193, 112, 8, 1582472690790838842535505875244893180201631818021903696567⟩,
  ⟨229, 107, 7, 633619900869492398953923767063397425924922229296801623194271707982401⟩]

def l28_6 : List (Nat × Nat) := []

theorem a28_6 : (g28_6).all (G33.approved 28 6 11) = true := by decide +kernel

theorem s28_6_0 : G33.spanB (G33.checked g28_6 l28_6) 0 128 = true := by decide +kernel

theorem s28_6_128 : G33.spanB (G33.checked g28_6 l28_6) 128 128 = true := by decide +kernel

theorem s28_6_256 : G33.spanB (G33.checked g28_6 l28_6) 256 128 = true := by decide +kernel

theorem s28_6_384 : G33.spanB (G33.checked g28_6 l28_6) 384 128 = true := by decide +kernel

theorem s28_6_512 : G33.spanB (G33.checked g28_6 l28_6) 512 128 = true := by decide +kernel

theorem s28_6_640 : G33.spanB (G33.checked g28_6 l28_6) 640 128 = true := by decide +kernel

theorem s28_6_768 : G33.spanB (G33.checked g28_6 l28_6) 768 128 = true := by decide +kernel

theorem s28_6_896 : G33.spanB (G33.checked g28_6 l28_6) 896 128 = true := by decide +kernel

theorem s28_6_1024 : G33.spanB (G33.checked g28_6 l28_6) 1024 128 = true := by decide +kernel

theorem s28_6_1152 : G33.spanB (G33.checked g28_6 l28_6) 1152 128 = true := by decide +kernel

theorem s28_6_1280 : G33.spanB (G33.checked g28_6 l28_6) 1280 128 = true := by decide +kernel

theorem s28_6_1408 : G33.spanB (G33.checked g28_6 l28_6) 1408 128 = true := by decide +kernel

theorem s28_6_1536 : G33.spanB (G33.checked g28_6 l28_6) 1536 128 = true := by decide +kernel

theorem e28_6 : ∀ j, j < 1664 → G33.checked g28_6 l28_6 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s28_6_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s28_6_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s28_6_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s28_6_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s28_6_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s28_6_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s28_6_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s28_6_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s28_6_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s28_6_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s28_6_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s28_6_1408 (by omega) (by omega)
  exact G33.readSpan s28_6_1536 (by omega) (by omega)

theorem shut28_6 : G33.Shut 11 (28, 6) :=
  G33.finish (G33.packCert g28_6 a28_6 e28_6) (by
    intro t ht
    simp [l28_6] at ht)

def g28_7 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 51666259040⟩,
  ⟨37, 31, 10, 1393975625⟩,
  ⟨61, 11, 9, 669198516234592352⟩,
  ⟨61, 50, 9, 950596522229808⟩,
  ⟨73, 27, 9, 4727213260444483524768⟩,
  ⟨73, 46, 9, 2808880319038849756872⟩,
  ⟨97, 22, 9, 1551065606736047658585067855⟩,
  ⟨97, 75, 9, 2561500789462583126999014944⟩,
  ⟨109, 33, 8, 94768049934157039347237984145417⟩,
  ⟨109, 76, 8, 1836796260603988185217880916624⟩,
  ⟨157, 28, 8, 25807054013310163973753292444318228801401755655⟩,
  ⟨157, 129, 8, 5780515678649011860430789085476189247039213840⟩,
  ⟨181, 19, 8, 1425306250491632052727574493533623825419496433215646168⟩,
  ⟨181, 162, 8, 791703236163664543256656357486876113395961156621305860⟩,
  ⟨193, 81, 8, 7287415203670170517672745500114205383491827722436862809094⟩,
  ⟨193, 112, 8, 1778080162545594493067004857521277551402449373045442732432⟩,
  ⟨229, 107, 7, 493337086307718424152160507653063146912770798086608952696339937190370⟩]

def l28_7 : List (Nat × Nat) := []

theorem a28_7 : (g28_7).all (G33.approved 28 7 11) = true := by decide +kernel

theorem s28_7_0 : G33.spanB (G33.checked g28_7 l28_7) 0 128 = true := by decide +kernel

theorem s28_7_128 : G33.spanB (G33.checked g28_7 l28_7) 128 128 = true := by decide +kernel

theorem s28_7_256 : G33.spanB (G33.checked g28_7 l28_7) 256 128 = true := by decide +kernel

theorem s28_7_384 : G33.spanB (G33.checked g28_7 l28_7) 384 128 = true := by decide +kernel

theorem s28_7_512 : G33.spanB (G33.checked g28_7 l28_7) 512 128 = true := by decide +kernel

theorem s28_7_640 : G33.spanB (G33.checked g28_7 l28_7) 640 128 = true := by decide +kernel

theorem s28_7_768 : G33.spanB (G33.checked g28_7 l28_7) 768 128 = true := by decide +kernel

theorem s28_7_896 : G33.spanB (G33.checked g28_7 l28_7) 896 128 = true := by decide +kernel

theorem s28_7_1024 : G33.spanB (G33.checked g28_7 l28_7) 1024 128 = true := by decide +kernel

theorem s28_7_1152 : G33.spanB (G33.checked g28_7 l28_7) 1152 128 = true := by decide +kernel

theorem s28_7_1280 : G33.spanB (G33.checked g28_7 l28_7) 1280 128 = true := by decide +kernel

theorem s28_7_1408 : G33.spanB (G33.checked g28_7 l28_7) 1408 128 = true := by decide +kernel

theorem s28_7_1536 : G33.spanB (G33.checked g28_7 l28_7) 1536 128 = true := by decide +kernel

theorem e28_7 : ∀ j, j < 1664 → G33.checked g28_7 l28_7 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s28_7_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s28_7_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s28_7_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s28_7_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s28_7_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s28_7_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s28_7_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s28_7_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s28_7_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s28_7_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s28_7_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s28_7_1408 (by omega) (by omega)
  exact G33.readSpan s28_7_1536 (by omega) (by omega)

theorem shut28_7 : G33.Shut 11 (28, 7) :=
  G33.finish (G33.packCert g28_7 a28_7 e28_7) (by
    intro t ht
    simp [l28_7] at ht)

end QEG
