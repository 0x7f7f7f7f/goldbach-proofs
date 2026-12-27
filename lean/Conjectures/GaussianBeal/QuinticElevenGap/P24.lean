import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 21+11i, 21+12i, 21+13i, 21+14i, 21+15i, 21+16i, 21+17i, 21+18i, 21+19i, 21+20i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g21_11 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 52078859674⟩,
  ⟨37, 31, 10, 10742514593⟩,
  ⟨61, 11, 9, 669374406688763217⟩,
  ⟨61, 50, 9, 298751078958105122⟩,
  ⟨73, 27, 9, 7683623140011668966528⟩,
  ⟨73, 46, 9, 11309735114307971424⟩,
  ⟨97, 22, 9, 120985367535822317944806848523⟩,
  ⟨97, 75, 9, 13661774442040416696836605057⟩,
  ⟨109, 33, 8, 289392024436859661586592447023136⟩,
  ⟨109, 76, 8, 46933154005087037193667078863360⟩,
  ⟨157, 28, 8, 27230030319517976393334176325392836987331832840⟩,
  ⟨157, 129, 8, 6739851408741242331764316286319873353404395557⟩,
  ⟨181, 19, 8, 320509511808989975121550915103258654443965393649938571⟩,
  ⟨181, 162, 8, 2790025087203899434557699859245838994283148373899101427⟩,
  ⟨193, 81, 8, 7949294010574167536357582301273723965318008118465440552760⟩,
  ⟨193, 112, 8, 1582720688515721643227504134438648562457355714555187072014⟩,
  ⟨229, 107, 7, 548506770220907941066318437348400008414381700888455578911981118173263⟩,
  ⟨229, 122, 7, 55548795411446567733151430744434159663800756791745150153176893497353⟩,
  ⟨241, 64, 7, 314976117967205088390549205119447909777446326766965950938078300099575296⟩]

def l21_11 : List (Nat × Nat) := []

theorem a21_11 : (g21_11).all (G33.approved 21 11 11) = true := by decide +kernel

theorem s21_11_0 : G33.spanB (G33.checked g21_11 l21_11) 0 128 = true := by decide +kernel

theorem s21_11_128 : G33.spanB (G33.checked g21_11 l21_11) 128 128 = true := by decide +kernel

theorem s21_11_256 : G33.spanB (G33.checked g21_11 l21_11) 256 128 = true := by decide +kernel

theorem s21_11_384 : G33.spanB (G33.checked g21_11 l21_11) 384 128 = true := by decide +kernel

theorem s21_11_512 : G33.spanB (G33.checked g21_11 l21_11) 512 128 = true := by decide +kernel

theorem s21_11_640 : G33.spanB (G33.checked g21_11 l21_11) 640 128 = true := by decide +kernel

theorem s21_11_768 : G33.spanB (G33.checked g21_11 l21_11) 768 128 = true := by decide +kernel

theorem s21_11_896 : G33.spanB (G33.checked g21_11 l21_11) 896 128 = true := by decide +kernel

theorem s21_11_1024 : G33.spanB (G33.checked g21_11 l21_11) 1024 128 = true := by decide +kernel

theorem s21_11_1152 : G33.spanB (G33.checked g21_11 l21_11) 1152 128 = true := by decide +kernel

theorem s21_11_1280 : G33.spanB (G33.checked g21_11 l21_11) 1280 128 = true := by decide +kernel

theorem s21_11_1408 : G33.spanB (G33.checked g21_11 l21_11) 1408 128 = true := by decide +kernel

theorem s21_11_1536 : G33.spanB (G33.checked g21_11 l21_11) 1536 128 = true := by decide +kernel

theorem e21_11 : ∀ j, j < 1664 → G33.checked g21_11 l21_11 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s21_11_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s21_11_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s21_11_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s21_11_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s21_11_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s21_11_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s21_11_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s21_11_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s21_11_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s21_11_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s21_11_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s21_11_1408 (by omega) (by omega)
  exact G33.readSpan s21_11_1536 (by omega) (by omega)

theorem shut21_11 : G33.Shut 11 (21, 11) :=
  G33.finish (G33.packCert g21_11 a21_11 e21_11) (by
    intro t ht
    simp [l21_11] at ht)

def g21_12 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 16743794376⟩,
  ⟨37, 31, 10, 1393975625⟩,
  ⟨61, 11, 9, 1160259719500677144⟩,
  ⟨61, 50, 9, 226451025463193601⟩,
  ⟨73, 27, 9, 907479021627943821580⟩,
  ⟨73, 46, 9, 1296701423000696435908⟩,
  ⟨97, 22, 9, 11535575195864282903063429448⟩,
  ⟨97, 75, 9, 90759506429972815969912382660⟩,
  ⟨109, 33, 8, 182543594197622043440820194031671⟩,
  ⟨109, 76, 8, 182690666163166435055457536868676⟩,
  ⟨157, 28, 8, 23204014623795759141099959413844691119387971728⟩,
  ⟨157, 129, 8, 102552868538451587513692841731604528369482335267⟩,
  ⟨181, 19, 8, 2985581858027166127011863894755259566690784511467954779⟩,
  ⟨181, 162, 8, 2318269090281113765809446067068832677035085237244662979⟩,
  ⟨193, 81, 8, 6696485368473851703868100613309855019953996879962780049600⟩,
  ⟨193, 112, 8, 7478581233631370002326867529672628725363839248319834792077⟩,
  ⟨229, 107, 7, 11511629709801915896299611495351882069045437443488961653808165438274⟩]

def l21_12 : List (Nat × Nat) := []

theorem a21_12 : (g21_12).all (G33.approved 21 12 11) = true := by decide +kernel

theorem s21_12_0 : G33.spanB (G33.checked g21_12 l21_12) 0 128 = true := by decide +kernel

theorem s21_12_128 : G33.spanB (G33.checked g21_12 l21_12) 128 128 = true := by decide +kernel

theorem s21_12_256 : G33.spanB (G33.checked g21_12 l21_12) 256 128 = true := by decide +kernel

theorem s21_12_384 : G33.spanB (G33.checked g21_12 l21_12) 384 128 = true := by decide +kernel

theorem s21_12_512 : G33.spanB (G33.checked g21_12 l21_12) 512 128 = true := by decide +kernel

theorem s21_12_640 : G33.spanB (G33.checked g21_12 l21_12) 640 128 = true := by decide +kernel

theorem s21_12_768 : G33.spanB (G33.checked g21_12 l21_12) 768 128 = true := by decide +kernel

theorem s21_12_896 : G33.spanB (G33.checked g21_12 l21_12) 896 128 = true := by decide +kernel

theorem s21_12_1024 : G33.spanB (G33.checked g21_12 l21_12) 1024 128 = true := by decide +kernel

theorem s21_12_1152 : G33.spanB (G33.checked g21_12 l21_12) 1152 128 = true := by decide +kernel

theorem s21_12_1280 : G33.spanB (G33.checked g21_12 l21_12) 1280 128 = true := by decide +kernel

theorem s21_12_1408 : G33.spanB (G33.checked g21_12 l21_12) 1408 128 = true := by decide +kernel

theorem s21_12_1536 : G33.spanB (G33.checked g21_12 l21_12) 1536 128 = true := by decide +kernel

theorem e21_12 : ∀ j, j < 1664 → G33.checked g21_12 l21_12 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s21_12_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s21_12_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s21_12_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s21_12_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s21_12_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s21_12_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s21_12_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s21_12_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s21_12_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s21_12_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s21_12_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s21_12_1408 (by omega) (by omega)
  exact G33.readSpan s21_12_1536 (by omega) (by omega)

theorem shut21_12 : G33.Shut 11 (21, 12) :=
  G33.finish (G33.packCert g21_12 a21_12 e21_12) (by
    intro t ht
    simp [l21_12] at ht)

def g21_13 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 46006609920⟩,
  ⟨37, 31, 10, 36777329870⟩,
  ⟨61, 11, 9, 1312208762290969896⟩,
  ⟨61, 50, 9, 1455791217086302987⟩,
  ⟨73, 27, 9, 1372442859284095565859⟩,
  ⟨73, 46, 9, 6826606703815942367232⟩,
  ⟨97, 22, 9, 1559541798184799316178179944⟩,
  ⟨97, 75, 9, 124032571703676795661244776500⟩,
  ⟨109, 33, 8, 447813113775751045174121944125826⟩,
  ⟨109, 76, 8, 163247189732901579739091899412482⟩,
  ⟨157, 28, 8, 1918077983876370129255814423168032728368162384⟩,
  ⟨157, 129, 8, 117080722651824928168735947856846338473521750077⟩,
  ⟨181, 19, 8, 17401129489689240772309244911642636185262194739102272⟩,
  ⟨181, 162, 8, 708278892258645789961021094138207763677572660319497434⟩,
  ⟨193, 81, 8, 3604431055693074207269334129938356347931145637975088833224⟩,
  ⟨193, 112, 8, 7380944566388045136296417004489605161862061729214756391341⟩,
  ⟨229, 107, 7, 14640117122704073064745479330707829635208345731722198842297004755464⟩]

def l21_13 : List (Nat × Nat) := []

theorem a21_13 : (g21_13).all (G33.approved 21 13 11) = true := by decide +kernel

theorem s21_13_0 : G33.spanB (G33.checked g21_13 l21_13) 0 128 = true := by decide +kernel

theorem s21_13_128 : G33.spanB (G33.checked g21_13 l21_13) 128 128 = true := by decide +kernel

theorem s21_13_256 : G33.spanB (G33.checked g21_13 l21_13) 256 128 = true := by decide +kernel

theorem s21_13_384 : G33.spanB (G33.checked g21_13 l21_13) 384 128 = true := by decide +kernel

theorem s21_13_512 : G33.spanB (G33.checked g21_13 l21_13) 512 128 = true := by decide +kernel

theorem s21_13_640 : G33.spanB (G33.checked g21_13 l21_13) 640 128 = true := by decide +kernel

theorem s21_13_768 : G33.spanB (G33.checked g21_13 l21_13) 768 128 = true := by decide +kernel

theorem s21_13_896 : G33.spanB (G33.checked g21_13 l21_13) 896 128 = true := by decide +kernel

theorem s21_13_1024 : G33.spanB (G33.checked g21_13 l21_13) 1024 128 = true := by decide +kernel

theorem s21_13_1152 : G33.spanB (G33.checked g21_13 l21_13) 1152 128 = true := by decide +kernel

theorem s21_13_1280 : G33.spanB (G33.checked g21_13 l21_13) 1280 128 = true := by decide +kernel

theorem s21_13_1408 : G33.spanB (G33.checked g21_13 l21_13) 1408 128 = true := by decide +kernel

theorem s21_13_1536 : G33.spanB (G33.checked g21_13 l21_13) 1536 128 = true := by decide +kernel

theorem e21_13 : ∀ j, j < 1664 → G33.checked g21_13 l21_13 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s21_13_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s21_13_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s21_13_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s21_13_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s21_13_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s21_13_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s21_13_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s21_13_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s21_13_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s21_13_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s21_13_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s21_13_1408 (by omega) (by omega)
  exact G33.readSpan s21_13_1536 (by omega) (by omega)

theorem shut21_13 : G33.Shut 11 (21, 13) :=
  G33.finish (G33.packCert g21_13 a21_13 e21_13) (by
    intro t ht
    simp [l21_13] at ht)

def g21_14 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 64961474661⟩,
  ⟨37, 31, 10, 18260110379⟩,
  ⟨61, 11, 9, 1193457612507842957⟩,
  ⟨61, 50, 9, 951009107527985⟩,
  ⟨73, 27, 9, 667438373662504325570⟩,
  ⟨73, 46, 9, 5405527654548002844419⟩,
  ⟨97, 22, 9, 40869362154748009321844787276⟩,
  ⟨97, 75, 9, 16540569887190709953213047124⟩,
  ⟨109, 33, 8, 71052305476728445900742673697280⟩,
  ⟨109, 76, 8, 165609965215303046218118834755920⟩,
  ⟨157, 28, 8, 37471040548731986876418391138911669952079201009⟩,
  ⟨157, 129, 8, 148837118838990163529424955224296534006054258690⟩,
  ⟨181, 19, 8, 215645485649318485547193055318565085546480947496266890⟩,
  ⟨181, 162, 8, 1922039806349895503282060232601409460467972087683764373⟩,
  ⟨193, 81, 8, 490487631144667847592451894111971483351017808234601203145⟩,
  ⟨193, 112, 8, 6669674757444445778198052142801018145118693867184112282142⟩,
  ⟨229, 107, 7, 12701663151847732310377708805173118076749329357549389127887219669141⟩,
  ⟨229, 122, 7, 168927634908834341071323425342505266262094254577017918235436613635078⟩]

def l21_14 : List (Nat × Nat) := []

theorem a21_14 : (g21_14).all (G33.approved 21 14 11) = true := by decide +kernel

theorem s21_14_0 : G33.spanB (G33.checked g21_14 l21_14) 0 128 = true := by decide +kernel

theorem s21_14_128 : G33.spanB (G33.checked g21_14 l21_14) 128 128 = true := by decide +kernel

theorem s21_14_256 : G33.spanB (G33.checked g21_14 l21_14) 256 128 = true := by decide +kernel

theorem s21_14_384 : G33.spanB (G33.checked g21_14 l21_14) 384 128 = true := by decide +kernel

theorem s21_14_512 : G33.spanB (G33.checked g21_14 l21_14) 512 128 = true := by decide +kernel

theorem s21_14_640 : G33.spanB (G33.checked g21_14 l21_14) 640 128 = true := by decide +kernel

theorem s21_14_768 : G33.spanB (G33.checked g21_14 l21_14) 768 128 = true := by decide +kernel

theorem s21_14_896 : G33.spanB (G33.checked g21_14 l21_14) 896 128 = true := by decide +kernel

theorem s21_14_1024 : G33.spanB (G33.checked g21_14 l21_14) 1024 128 = true := by decide +kernel

theorem s21_14_1152 : G33.spanB (G33.checked g21_14 l21_14) 1152 128 = true := by decide +kernel

theorem s21_14_1280 : G33.spanB (G33.checked g21_14 l21_14) 1280 128 = true := by decide +kernel

theorem s21_14_1408 : G33.spanB (G33.checked g21_14 l21_14) 1408 128 = true := by decide +kernel

theorem s21_14_1536 : G33.spanB (G33.checked g21_14 l21_14) 1536 128 = true := by decide +kernel

theorem e21_14 : ∀ j, j < 1664 → G33.checked g21_14 l21_14 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s21_14_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s21_14_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s21_14_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s21_14_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s21_14_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s21_14_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s21_14_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s21_14_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s21_14_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s21_14_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s21_14_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s21_14_1408 (by omega) (by omega)
  exact G33.readSpan s21_14_1536 (by omega) (by omega)

theorem shut21_14 : G33.Shut 11 (21, 14) :=
  G33.finish (G33.packCert g21_14 a21_14 e21_14) (by
    intro t ht
    simp [l21_14] at ht)

def g21_15 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 71613566275⟩,
  ⟨37, 31, 10, 29356015634⟩,
  ⟨61, 11, 9, 2657387869636897⟩,
  ⟨61, 50, 9, 1229485310019217672⟩,
  ⟨73, 27, 9, 4178775910927485927952⟩,
  ⟨73, 46, 9, 2827013329070809191136⟩,
  ⟨97, 22, 9, 82324330750202977733311627328⟩,
  ⟨97, 75, 9, 7740642303652554564063759637⟩,
  ⟨109, 33, 8, 276413441998823216785268488537662⟩,
  ⟨109, 76, 8, 144536968535114454138942629995073⟩,
  ⟨157, 28, 8, 26987653197822706207176200676993631601267531952⟩,
  ⟨157, 129, 8, 74261572717700865581061119375073322030776751168⟩,
  ⟨181, 19, 8, 517441740328655042947042322005651923841394445006209745⟩,
  ⟨181, 162, 8, 105649222152823322423134361332733266676342294166049410⟩,
  ⟨193, 81, 8, 6755507680737548435172380720181937781496237725448768869794⟩,
  ⟨193, 112, 8, 796919756826097194531656347980416107756319629446214688052⟩,
  ⟨229, 107, 7, 434031500828921230760096163719204974922958075769795232191939222873128⟩]

def l21_15 : List (Nat × Nat) := []

theorem a21_15 : (g21_15).all (G33.approved 21 15 11) = true := by decide +kernel

theorem s21_15_0 : G33.spanB (G33.checked g21_15 l21_15) 0 128 = true := by decide +kernel

theorem s21_15_128 : G33.spanB (G33.checked g21_15 l21_15) 128 128 = true := by decide +kernel

theorem s21_15_256 : G33.spanB (G33.checked g21_15 l21_15) 256 128 = true := by decide +kernel

theorem s21_15_384 : G33.spanB (G33.checked g21_15 l21_15) 384 128 = true := by decide +kernel

theorem s21_15_512 : G33.spanB (G33.checked g21_15 l21_15) 512 128 = true := by decide +kernel

theorem s21_15_640 : G33.spanB (G33.checked g21_15 l21_15) 640 128 = true := by decide +kernel

theorem s21_15_768 : G33.spanB (G33.checked g21_15 l21_15) 768 128 = true := by decide +kernel

theorem s21_15_896 : G33.spanB (G33.checked g21_15 l21_15) 896 128 = true := by decide +kernel

theorem s21_15_1024 : G33.spanB (G33.checked g21_15 l21_15) 1024 128 = true := by decide +kernel

theorem s21_15_1152 : G33.spanB (G33.checked g21_15 l21_15) 1152 128 = true := by decide +kernel

theorem s21_15_1280 : G33.spanB (G33.checked g21_15 l21_15) 1280 128 = true := by decide +kernel

theorem s21_15_1408 : G33.spanB (G33.checked g21_15 l21_15) 1408 128 = true := by decide +kernel

theorem s21_15_1536 : G33.spanB (G33.checked g21_15 l21_15) 1536 128 = true := by decide +kernel

theorem e21_15 : ∀ j, j < 1664 → G33.checked g21_15 l21_15 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s21_15_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s21_15_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s21_15_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s21_15_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s21_15_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s21_15_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s21_15_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s21_15_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s21_15_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s21_15_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s21_15_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s21_15_1408 (by omega) (by omega)
  exact G33.readSpan s21_15_1536 (by omega) (by omega)

theorem shut21_15 : G33.Shut 11 (21, 15) :=
  G33.finish (G33.packCert g21_15 a21_15 e21_15) (by
    intro t ht
    simp [l21_15] at ht)

def g21_16 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 40863007037⟩,
  ⟨37, 31, 10, 104258352273⟩,
  ⟨61, 11, 9, 75278037629529392⟩,
  ⟨61, 50, 9, 1337717523566825613⟩,
  ⟨73, 27, 9, 1435640605801000896612⟩,
  ⟨73, 46, 9, 1256724517122068481097⟩,
  ⟨97, 22, 9, 104639783245430526952011351274⟩,
  ⟨97, 75, 9, 79800046049467778137407386132⟩,
  ⟨109, 33, 8, 204211217647823240795691923567627⟩,
  ⟨109, 76, 8, 11558696226195661618262321561913⟩,
  ⟨157, 28, 8, 35878066275309242984075811041163973697554908271⟩,
  ⟨157, 129, 8, 11646630217080461157990919617943658361929604244⟩,
  ⟨181, 19, 8, 1007970256509080416093350642002680417676991436824602504⟩,
  ⟨181, 162, 8, 59866189920104150122531924414235871518728745258090816⟩,
  ⟨193, 81, 8, 9268925336241114564280411846173900039592697952037888872530⟩,
  ⟨193, 112, 8, 5497257577787814028252494274912631647976125861124925390861⟩]

def l21_16 : List (Nat × Nat) := []

theorem a21_16 : (g21_16).all (G33.approved 21 16 11) = true := by decide +kernel

theorem s21_16_0 : G33.spanB (G33.checked g21_16 l21_16) 0 128 = true := by decide +kernel

theorem s21_16_128 : G33.spanB (G33.checked g21_16 l21_16) 128 128 = true := by decide +kernel

theorem s21_16_256 : G33.spanB (G33.checked g21_16 l21_16) 256 128 = true := by decide +kernel

theorem s21_16_384 : G33.spanB (G33.checked g21_16 l21_16) 384 128 = true := by decide +kernel

theorem s21_16_512 : G33.spanB (G33.checked g21_16 l21_16) 512 128 = true := by decide +kernel

theorem s21_16_640 : G33.spanB (G33.checked g21_16 l21_16) 640 128 = true := by decide +kernel

theorem s21_16_768 : G33.spanB (G33.checked g21_16 l21_16) 768 128 = true := by decide +kernel

theorem s21_16_896 : G33.spanB (G33.checked g21_16 l21_16) 896 128 = true := by decide +kernel

theorem s21_16_1024 : G33.spanB (G33.checked g21_16 l21_16) 1024 128 = true := by decide +kernel

theorem s21_16_1152 : G33.spanB (G33.checked g21_16 l21_16) 1152 128 = true := by decide +kernel

theorem s21_16_1280 : G33.spanB (G33.checked g21_16 l21_16) 1280 128 = true := by decide +kernel

theorem s21_16_1408 : G33.spanB (G33.checked g21_16 l21_16) 1408 128 = true := by decide +kernel

theorem s21_16_1536 : G33.spanB (G33.checked g21_16 l21_16) 1536 128 = true := by decide +kernel

theorem e21_16 : ∀ j, j < 1664 → G33.checked g21_16 l21_16 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s21_16_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s21_16_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s21_16_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s21_16_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s21_16_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s21_16_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s21_16_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s21_16_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s21_16_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s21_16_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s21_16_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s21_16_1408 (by omega) (by omega)
  exact G33.readSpan s21_16_1536 (by omega) (by omega)

theorem shut21_16 : G33.Shut 11 (21, 16) :=
  G33.finish (G33.packCert g21_16 a21_16 e21_16) (by
    intro t ht
    simp [l21_16] at ht)

def g21_17 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 86711124⟩,
  ⟨37, 31, 10, 71555327024⟩,
  ⟨61, 11, 9, 156662828856512512⟩,
  ⟨61, 50, 9, 108475105466098852⟩,
  ⟨73, 27, 9, 4870491368889959854168⟩,
  ⟨73, 46, 9, 6041388139249378920331⟩,
  ⟨97, 22, 9, 114356197494416779239247005882⟩,
  ⟨97, 75, 9, 12392103946405933399121402696⟩,
  ⟨109, 33, 8, 81867544214124593263320411220676⟩,
  ⟨109, 76, 8, 53727217064463888612655575110916⟩,
  ⟨157, 28, 8, 44075218538486492831127608421144692735441373060⟩,
  ⟨157, 129, 8, 62085677646881079212706577339780810323523809799⟩,
  ⟨181, 19, 8, 670841626175555533562299014446590562446965996597289144⟩,
  ⟨181, 162, 8, 1943815449202443791439829315764316838833342713766809136⟩,
  ⟨193, 81, 8, 3058930425181305775302469746936780819857099029052872416920⟩,
  ⟨193, 112, 8, 6423122731881392399074541863562251672266461538075624884868⟩,
  ⟨229, 107, 7, 328971358110649704027562254793890604893086217299054271344527064498197⟩,
  ⟨229, 122, 7, 31284744271897134952788693012340739601571025189942641288443600355403⟩,
  ⟨241, 64, 7, 406537777213539997297131389176387552938222086633513578806003950460207314⟩]

def l21_17 : List (Nat × Nat) := []

theorem a21_17 : (g21_17).all (G33.approved 21 17 11) = true := by decide +kernel

theorem s21_17_0 : G33.spanB (G33.checked g21_17 l21_17) 0 128 = true := by decide +kernel

theorem s21_17_128 : G33.spanB (G33.checked g21_17 l21_17) 128 128 = true := by decide +kernel

theorem s21_17_256 : G33.spanB (G33.checked g21_17 l21_17) 256 128 = true := by decide +kernel

theorem s21_17_384 : G33.spanB (G33.checked g21_17 l21_17) 384 128 = true := by decide +kernel

theorem s21_17_512 : G33.spanB (G33.checked g21_17 l21_17) 512 128 = true := by decide +kernel

theorem s21_17_640 : G33.spanB (G33.checked g21_17 l21_17) 640 128 = true := by decide +kernel

theorem s21_17_768 : G33.spanB (G33.checked g21_17 l21_17) 768 128 = true := by decide +kernel

theorem s21_17_896 : G33.spanB (G33.checked g21_17 l21_17) 896 128 = true := by decide +kernel

theorem s21_17_1024 : G33.spanB (G33.checked g21_17 l21_17) 1024 128 = true := by decide +kernel

theorem s21_17_1152 : G33.spanB (G33.checked g21_17 l21_17) 1152 128 = true := by decide +kernel

theorem s21_17_1280 : G33.spanB (G33.checked g21_17 l21_17) 1280 128 = true := by decide +kernel

theorem s21_17_1408 : G33.spanB (G33.checked g21_17 l21_17) 1408 128 = true := by decide +kernel

theorem s21_17_1536 : G33.spanB (G33.checked g21_17 l21_17) 1536 128 = true := by decide +kernel

theorem e21_17 : ∀ j, j < 1664 → G33.checked g21_17 l21_17 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s21_17_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s21_17_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s21_17_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s21_17_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s21_17_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s21_17_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s21_17_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s21_17_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s21_17_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s21_17_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s21_17_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s21_17_1408 (by omega) (by omega)
  exact G33.readSpan s21_17_1536 (by omega) (by omega)

theorem shut21_17 : G33.Shut 11 (21, 17) :=
  G33.finish (G33.packCert g21_17 a21_17 e21_17) (by
    intro t ht
    simp [l21_17] at ht)

def g21_18 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 20804803056⟩,
  ⟨37, 31, 10, 96276644108⟩,
  ⟨61, 11, 9, 563468302961936⟩,
  ⟨61, 50, 9, 72058043671751936⟩,
  ⟨73, 27, 9, 1721965954347017982722⟩,
  ⟨73, 46, 9, 1337727298461317206153⟩,
  ⟨97, 22, 9, 5539471731418081267142199360⟩,
  ⟨97, 75, 9, 40571903547513000413546053908⟩,
  ⟨109, 33, 8, 270488834809631834163268087287172⟩,
  ⟨109, 76, 8, 324803369488570788625938003758084⟩,
  ⟨157, 28, 8, 13708339211575646836353676147853172734421665823⟩,
  ⟨157, 129, 8, 166534147867778590734620356844345576682043343648⟩,
  ⟨181, 19, 8, 180536543744806519700983700520703367714032230401641415⟩,
  ⟨181, 162, 8, 1680670313279076411459997071601791683145914818706426146⟩,
  ⟨193, 81, 8, 1692392152110633498778711106202565119915729522739664478680⟩,
  ⟨193, 112, 8, 3163271484009365306446924230304209830292824460343594213024⟩,
  ⟨229, 107, 7, 220008518297740893364007098557582928744723818368250448361492891068065⟩,
  ⟨229, 122, 7, 125163967230514343237895171543536456602978624719344083644952358297660⟩]

def l21_18 : List (Nat × Nat) := []

theorem a21_18 : (g21_18).all (G33.approved 21 18 11) = true := by decide +kernel

theorem s21_18_0 : G33.spanB (G33.checked g21_18 l21_18) 0 128 = true := by decide +kernel

theorem s21_18_128 : G33.spanB (G33.checked g21_18 l21_18) 128 128 = true := by decide +kernel

theorem s21_18_256 : G33.spanB (G33.checked g21_18 l21_18) 256 128 = true := by decide +kernel

theorem s21_18_384 : G33.spanB (G33.checked g21_18 l21_18) 384 128 = true := by decide +kernel

theorem s21_18_512 : G33.spanB (G33.checked g21_18 l21_18) 512 128 = true := by decide +kernel

theorem s21_18_640 : G33.spanB (G33.checked g21_18 l21_18) 640 128 = true := by decide +kernel

theorem s21_18_768 : G33.spanB (G33.checked g21_18 l21_18) 768 128 = true := by decide +kernel

theorem s21_18_896 : G33.spanB (G33.checked g21_18 l21_18) 896 128 = true := by decide +kernel

theorem s21_18_1024 : G33.spanB (G33.checked g21_18 l21_18) 1024 128 = true := by decide +kernel

theorem s21_18_1152 : G33.spanB (G33.checked g21_18 l21_18) 1152 128 = true := by decide +kernel

theorem s21_18_1280 : G33.spanB (G33.checked g21_18 l21_18) 1280 128 = true := by decide +kernel

theorem s21_18_1408 : G33.spanB (G33.checked g21_18 l21_18) 1408 128 = true := by decide +kernel

theorem s21_18_1536 : G33.spanB (G33.checked g21_18 l21_18) 1536 128 = true := by decide +kernel

theorem e21_18 : ∀ j, j < 1664 → G33.checked g21_18 l21_18 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s21_18_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s21_18_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s21_18_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s21_18_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s21_18_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s21_18_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s21_18_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s21_18_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s21_18_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s21_18_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s21_18_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s21_18_1408 (by omega) (by omega)
  exact G33.readSpan s21_18_1536 (by omega) (by omega)

theorem shut21_18 : G33.Shut 11 (21, 18) :=
  G33.finish (G33.packCert g21_18 a21_18 e21_18) (by
    intro t ht
    simp [l21_18] at ht)

def g21_19 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 96276644108⟩,
  ⟨37, 31, 10, 20804803056⟩,
  ⟨61, 11, 9, 229108037791757344⟩,
  ⟨61, 50, 9, 1752474268973154392⟩,
  ⟨73, 27, 9, 1939225320601191276686⟩,
  ⟨73, 46, 9, 537558683001046698596⟩,
  ⟨97, 22, 9, 133853029458955238932417910925⟩,
  ⟨97, 75, 9, 87197789986168170004896559796⟩,
  ⟨109, 33, 8, 397979161447889630890724368319836⟩,
  ⟨109, 76, 8, 174959542040213265832536644378660⟩,
  ⟨157, 28, 8, 119889373393730603455691822239548194457439469733⟩,
  ⟨157, 129, 8, 99296886301335325892503439994171339904884376228⟩,
  ⟨181, 19, 8, 660458484692645411163809668856069966826165820250415580⟩,
  ⟨181, 162, 8, 551326812763817752401778793027630919338410323520537873⟩,
  ⟨193, 81, 8, 7287415203670170517672745500114205383491827722436862809094⟩,
  ⟨193, 112, 8, 5106660620221257237799452669156556293884470431333336933416⟩,
  ⟨229, 107, 7, 566475352458703140904054201846183126045429155404920673077286028781204⟩]

def l21_19 : List (Nat × Nat) := []

theorem a21_19 : (g21_19).all (G33.approved 21 19 11) = true := by decide +kernel

theorem s21_19_0 : G33.spanB (G33.checked g21_19 l21_19) 0 128 = true := by decide +kernel

theorem s21_19_128 : G33.spanB (G33.checked g21_19 l21_19) 128 128 = true := by decide +kernel

theorem s21_19_256 : G33.spanB (G33.checked g21_19 l21_19) 256 128 = true := by decide +kernel

theorem s21_19_384 : G33.spanB (G33.checked g21_19 l21_19) 384 128 = true := by decide +kernel

theorem s21_19_512 : G33.spanB (G33.checked g21_19 l21_19) 512 128 = true := by decide +kernel

theorem s21_19_640 : G33.spanB (G33.checked g21_19 l21_19) 640 128 = true := by decide +kernel

theorem s21_19_768 : G33.spanB (G33.checked g21_19 l21_19) 768 128 = true := by decide +kernel

theorem s21_19_896 : G33.spanB (G33.checked g21_19 l21_19) 896 128 = true := by decide +kernel

theorem s21_19_1024 : G33.spanB (G33.checked g21_19 l21_19) 1024 128 = true := by decide +kernel

theorem s21_19_1152 : G33.spanB (G33.checked g21_19 l21_19) 1152 128 = true := by decide +kernel

theorem s21_19_1280 : G33.spanB (G33.checked g21_19 l21_19) 1280 128 = true := by decide +kernel

theorem s21_19_1408 : G33.spanB (G33.checked g21_19 l21_19) 1408 128 = true := by decide +kernel

theorem s21_19_1536 : G33.spanB (G33.checked g21_19 l21_19) 1536 128 = true := by decide +kernel

theorem e21_19 : ∀ j, j < 1664 → G33.checked g21_19 l21_19 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s21_19_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s21_19_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s21_19_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s21_19_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s21_19_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s21_19_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s21_19_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s21_19_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s21_19_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s21_19_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s21_19_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s21_19_1408 (by omega) (by omega)
  exact G33.readSpan s21_19_1536 (by omega) (by omega)

theorem shut21_19 : G33.Shut 11 (21, 19) :=
  G33.finish (G33.packCert g21_19 a21_19 e21_19) (by
    intro t ht
    simp [l21_19] at ht)

def g21_20 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 71555327024⟩,
  ⟨37, 31, 10, 86711124⟩,
  ⟨61, 11, 9, 82190738863137793⟩,
  ⟨61, 50, 9, 1373745221078200328⟩,
  ⟨73, 27, 9, 8339802586311690293848⟩,
  ⟨73, 46, 9, 4792717408779564237459⟩,
  ⟨97, 22, 9, 74079555823254701506482709184⟩,
  ⟨97, 75, 9, 119229484815911279796104505620⟩,
  ⟨109, 33, 8, 490633186908719840535977849264373⟩,
  ⟨109, 76, 8, 1836796260603988185217880916624⟩,
  ⟨157, 28, 8, 120637292643061621030984932017296727439257152096⟩,
  ⟨157, 129, 8, 149666142023599952980044794337085626587173390532⟩,
  ⟨181, 19, 8, 1916944110017549651368249934533729104789167819272340144⟩,
  ⟨181, 162, 8, 1775693846708009850335206940223356619543133887476261768⟩,
  ⟨193, 81, 8, 4977548757669761021236463873924611941748748582537432993540⟩,
  ⟨193, 112, 8, 1668696576852378742209238356601309890810645221358058161542⟩,
  ⟨229, 107, 7, 101546095738236439636701625525489081130234700508739660543568026021908⟩]

def l21_20 : List (Nat × Nat) := []

theorem a21_20 : (g21_20).all (G33.approved 21 20 11) = true := by decide +kernel

theorem s21_20_0 : G33.spanB (G33.checked g21_20 l21_20) 0 128 = true := by decide +kernel

theorem s21_20_128 : G33.spanB (G33.checked g21_20 l21_20) 128 128 = true := by decide +kernel

theorem s21_20_256 : G33.spanB (G33.checked g21_20 l21_20) 256 128 = true := by decide +kernel

theorem s21_20_384 : G33.spanB (G33.checked g21_20 l21_20) 384 128 = true := by decide +kernel

theorem s21_20_512 : G33.spanB (G33.checked g21_20 l21_20) 512 128 = true := by decide +kernel

theorem s21_20_640 : G33.spanB (G33.checked g21_20 l21_20) 640 128 = true := by decide +kernel

theorem s21_20_768 : G33.spanB (G33.checked g21_20 l21_20) 768 128 = true := by decide +kernel

theorem s21_20_896 : G33.spanB (G33.checked g21_20 l21_20) 896 128 = true := by decide +kernel

theorem s21_20_1024 : G33.spanB (G33.checked g21_20 l21_20) 1024 128 = true := by decide +kernel

theorem s21_20_1152 : G33.spanB (G33.checked g21_20 l21_20) 1152 128 = true := by decide +kernel

theorem s21_20_1280 : G33.spanB (G33.checked g21_20 l21_20) 1280 128 = true := by decide +kernel

theorem s21_20_1408 : G33.spanB (G33.checked g21_20 l21_20) 1408 128 = true := by decide +kernel

theorem s21_20_1536 : G33.spanB (G33.checked g21_20 l21_20) 1536 128 = true := by decide +kernel

theorem e21_20 : ∀ j, j < 1664 → G33.checked g21_20 l21_20 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s21_20_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s21_20_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s21_20_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s21_20_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s21_20_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s21_20_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s21_20_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s21_20_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s21_20_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s21_20_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s21_20_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s21_20_1408 (by omega) (by omega)
  exact G33.readSpan s21_20_1536 (by omega) (by omega)

theorem shut21_20 : G33.Shut 11 (21, 20) :=
  G33.finish (G33.packCert g21_20 a21_20 e21_20) (by
    intro t ht
    simp [l21_20] at ht)

end QEG
