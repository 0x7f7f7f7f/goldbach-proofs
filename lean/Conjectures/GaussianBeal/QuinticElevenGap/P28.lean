import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 23+6i, 23+7i, 23+8i, 23+9i, 23+10i, 23+11i, 23+12i, 23+13i, 23+14i, 23+15i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g23_6 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 9742504996⟩,
  ⟨37, 31, 10, 96276644108⟩,
  ⟨61, 11, 9, 1337717523566825613⟩,
  ⟨61, 50, 9, 1662539082713792282⟩,
  ⟨73, 27, 9, 4983071160895038410896⟩,
  ⟨73, 46, 9, 1372442859284095565859⟩,
  ⟨97, 22, 9, 24784922938697845911251543170⟩,
  ⟨97, 75, 9, 1551065606736047658585067855⟩,
  ⟨109, 33, 8, 494393338786247387250052802699648⟩,
  ⟨109, 76, 8, 30518026716214544694303372058561⟩,
  ⟨157, 28, 8, 26552001849158782845212990322110844904469252232⟩,
  ⟨157, 129, 8, 6781169354137801424045944001585147013586580782⟩,
  ⟨181, 19, 8, 1264381440180550711638915245860957497648655743233382992⟩,
  ⟨181, 162, 8, 1245814340686705497697589136049515344814257569184874516⟩,
  ⟨193, 81, 8, 10254050794492852096285122029005094490823465974429605765152⟩,
  ⟨193, 112, 8, 7987591059514284575424437908179196090123173530081025468752⟩,
  ⟨229, 107, 7, 714781430150231772068106953767562170868924359283352793646909793518189⟩,
  ⟨229, 122, 7, 620788097804829667170138267871890807618113853038498047764328010553875⟩]

def l23_6 : List (Nat × Nat) := []

theorem a23_6 : (g23_6).all (G33.approved 23 6 11) = true := by decide +kernel

theorem s23_6_0 : G33.spanB (G33.checked g23_6 l23_6) 0 128 = true := by decide +kernel

theorem s23_6_128 : G33.spanB (G33.checked g23_6 l23_6) 128 128 = true := by decide +kernel

theorem s23_6_256 : G33.spanB (G33.checked g23_6 l23_6) 256 128 = true := by decide +kernel

theorem s23_6_384 : G33.spanB (G33.checked g23_6 l23_6) 384 128 = true := by decide +kernel

theorem s23_6_512 : G33.spanB (G33.checked g23_6 l23_6) 512 128 = true := by decide +kernel

theorem s23_6_640 : G33.spanB (G33.checked g23_6 l23_6) 640 128 = true := by decide +kernel

theorem s23_6_768 : G33.spanB (G33.checked g23_6 l23_6) 768 128 = true := by decide +kernel

theorem s23_6_896 : G33.spanB (G33.checked g23_6 l23_6) 896 128 = true := by decide +kernel

theorem s23_6_1024 : G33.spanB (G33.checked g23_6 l23_6) 1024 128 = true := by decide +kernel

theorem s23_6_1152 : G33.spanB (G33.checked g23_6 l23_6) 1152 128 = true := by decide +kernel

theorem s23_6_1280 : G33.spanB (G33.checked g23_6 l23_6) 1280 128 = true := by decide +kernel

theorem s23_6_1408 : G33.spanB (G33.checked g23_6 l23_6) 1408 128 = true := by decide +kernel

theorem s23_6_1536 : G33.spanB (G33.checked g23_6 l23_6) 1536 128 = true := by decide +kernel

theorem e23_6 : ∀ j, j < 1664 → G33.checked g23_6 l23_6 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s23_6_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s23_6_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s23_6_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s23_6_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s23_6_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s23_6_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s23_6_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s23_6_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s23_6_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s23_6_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s23_6_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s23_6_1408 (by omega) (by omega)
  exact G33.readSpan s23_6_1536 (by omega) (by omega)

theorem shut23_6 : G33.Shut 11 (23, 6) :=
  G33.finish (G33.packCert g23_6 a23_6 e23_6) (by
    intro t ht
    simp [l23_6] at ht)

def g23_7 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 92646592514⟩,
  ⟨37, 31, 10, 20804803056⟩,
  ⟨61, 11, 9, 1229485310019217672⟩,
  ⟨61, 50, 9, 38299706551699844⟩,
  ⟨73, 27, 9, 5017531991240971229513⟩,
  ⟨73, 46, 9, 907479021627943821580⟩,
  ⟨97, 22, 9, 3880077524239547239233259908⟩,
  ⟨97, 75, 9, 19885357562818159289841123689⟩,
  ⟨109, 33, 8, 566739651453469154718096764815360⟩,
  ⟨109, 76, 8, 16610839447268358468131596624674⟩,
  ⟨157, 28, 8, 931431159247462068624610321092498711672893632⟩,
  ⟨157, 129, 8, 137440301310598031240919040705824330992325231061⟩,
  ⟨181, 19, 8, 2511322563139503457401283041431687444063460456475291757⟩,
  ⟨181, 162, 8, 193278478178331054759056252208898764949811171690587181⟩,
  ⟨193, 81, 8, 6770974384158542211375110861369720573971564269077258639507⟩,
  ⟨193, 112, 8, 7077172787770423005847598405861501507827649626137527477347⟩,
  ⟨229, 107, 7, 497157127820414616854137028833673992280080929174101825646648214193382⟩]

def l23_7 : List (Nat × Nat) := []

theorem a23_7 : (g23_7).all (G33.approved 23 7 11) = true := by decide +kernel

theorem s23_7_0 : G33.spanB (G33.checked g23_7 l23_7) 0 128 = true := by decide +kernel

theorem s23_7_128 : G33.spanB (G33.checked g23_7 l23_7) 128 128 = true := by decide +kernel

theorem s23_7_256 : G33.spanB (G33.checked g23_7 l23_7) 256 128 = true := by decide +kernel

theorem s23_7_384 : G33.spanB (G33.checked g23_7 l23_7) 384 128 = true := by decide +kernel

theorem s23_7_512 : G33.spanB (G33.checked g23_7 l23_7) 512 128 = true := by decide +kernel

theorem s23_7_640 : G33.spanB (G33.checked g23_7 l23_7) 640 128 = true := by decide +kernel

theorem s23_7_768 : G33.spanB (G33.checked g23_7 l23_7) 768 128 = true := by decide +kernel

theorem s23_7_896 : G33.spanB (G33.checked g23_7 l23_7) 896 128 = true := by decide +kernel

theorem s23_7_1024 : G33.spanB (G33.checked g23_7 l23_7) 1024 128 = true := by decide +kernel

theorem s23_7_1152 : G33.spanB (G33.checked g23_7 l23_7) 1152 128 = true := by decide +kernel

theorem s23_7_1280 : G33.spanB (G33.checked g23_7 l23_7) 1280 128 = true := by decide +kernel

theorem s23_7_1408 : G33.spanB (G33.checked g23_7 l23_7) 1408 128 = true := by decide +kernel

theorem s23_7_1536 : G33.spanB (G33.checked g23_7 l23_7) 1536 128 = true := by decide +kernel

theorem e23_7 : ∀ j, j < 1664 → G33.checked g23_7 l23_7 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s23_7_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s23_7_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s23_7_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s23_7_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s23_7_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s23_7_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s23_7_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s23_7_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s23_7_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s23_7_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s23_7_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s23_7_1408 (by omega) (by omega)
  exact G33.readSpan s23_7_1536 (by omega) (by omega)

theorem shut23_7 : G33.Shut 11 (23, 7) :=
  G33.finish (G33.packCert g23_7 a23_7 e23_7) (by
    intro t ht
    simp [l23_7] at ht)

def g23_8 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 73358778790⟩,
  ⟨37, 31, 10, 86711124⟩,
  ⟨61, 11, 9, 951009107527985⟩,
  ⟨61, 50, 9, 703134456154546388⟩,
  ⟨73, 27, 9, 3579957647053561934384⟩,
  ⟨73, 46, 9, 7683623140011668966528⟩,
  ⟨97, 22, 9, 11663419868496300269275219434⟩,
  ⟨97, 75, 9, 69614881227398585202097788232⟩,
  ⟨109, 33, 8, 367085213334742642329431117510800⟩,
  ⟨109, 76, 8, 36603541804409774878313322961547⟩,
  ⟨157, 28, 8, 137158370432113892182059965268290756688712509513⟩,
  ⟨157, 129, 8, 58829742289168403729764340211618335530388853776⟩,
  ⟨181, 19, 8, 604430800202401544610578411248333578307009499301112351⟩,
  ⟨181, 162, 8, 627014211324032491538333712853604298280739326024443678⟩,
  ⟨193, 81, 8, 6669732477125460657635336568179160969193887575923140611746⟩,
  ⟨193, 112, 8, 9317784859275729231352399089305123684860254845392790956548⟩,
  ⟨229, 107, 7, 100783864943102446250606041955292497300151646119051387627672136068670⟩,
  ⟨229, 122, 7, 674529768748190691736394670789129769730270450786156598348732593341504⟩]

def l23_8 : List (Nat × Nat) := []

theorem a23_8 : (g23_8).all (G33.approved 23 8 11) = true := by decide +kernel

theorem s23_8_0 : G33.spanB (G33.checked g23_8 l23_8) 0 128 = true := by decide +kernel

theorem s23_8_128 : G33.spanB (G33.checked g23_8 l23_8) 128 128 = true := by decide +kernel

theorem s23_8_256 : G33.spanB (G33.checked g23_8 l23_8) 256 128 = true := by decide +kernel

theorem s23_8_384 : G33.spanB (G33.checked g23_8 l23_8) 384 128 = true := by decide +kernel

theorem s23_8_512 : G33.spanB (G33.checked g23_8 l23_8) 512 128 = true := by decide +kernel

theorem s23_8_640 : G33.spanB (G33.checked g23_8 l23_8) 640 128 = true := by decide +kernel

theorem s23_8_768 : G33.spanB (G33.checked g23_8 l23_8) 768 128 = true := by decide +kernel

theorem s23_8_896 : G33.spanB (G33.checked g23_8 l23_8) 896 128 = true := by decide +kernel

theorem s23_8_1024 : G33.spanB (G33.checked g23_8 l23_8) 1024 128 = true := by decide +kernel

theorem s23_8_1152 : G33.spanB (G33.checked g23_8 l23_8) 1152 128 = true := by decide +kernel

theorem s23_8_1280 : G33.spanB (G33.checked g23_8 l23_8) 1280 128 = true := by decide +kernel

theorem s23_8_1408 : G33.spanB (G33.checked g23_8 l23_8) 1408 128 = true := by decide +kernel

theorem s23_8_1536 : G33.spanB (G33.checked g23_8 l23_8) 1536 128 = true := by decide +kernel

theorem e23_8 : ∀ j, j < 1664 → G33.checked g23_8 l23_8 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s23_8_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s23_8_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s23_8_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s23_8_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s23_8_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s23_8_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s23_8_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s23_8_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s23_8_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s23_8_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s23_8_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s23_8_1408 (by omega) (by omega)
  exact G33.readSpan s23_8_1536 (by omega) (by omega)

theorem shut23_8 : G33.Shut 11 (23, 8) :=
  G33.finish (G33.packCert g23_8 a23_8 e23_8) (by
    intro t ht
    simp [l23_8] at ht)

def g23_9 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 109003164194⟩,
  ⟨37, 31, 10, 40863007037⟩,
  ⟨61, 11, 9, 1455791217086302987⟩,
  ⟨61, 50, 9, 1764877223814909272⟩,
  ⟨73, 27, 9, 87929357781159085078⟩,
  ⟨73, 46, 9, 5368146953049295984401⟩,
  ⟨97, 22, 9, 1407690537185491805625159889⟩,
  ⟨97, 75, 9, 7583064110334916469439283667⟩,
  ⟨109, 33, 8, 399766045253557673627454167059488⟩,
  ⟨109, 76, 8, 355160432422227890847272169507146⟩,
  ⟨157, 28, 8, 50378809963565630851629452921562456146900428145⟩,
  ⟨157, 129, 8, 3083814231669728481155921124055361615852212268⟩,
  ⟨181, 19, 8, 1060393631665594704672819399387761605031019610571387528⟩,
  ⟨181, 162, 8, 2179494439003723204194438719217159982981925425928249656⟩,
  ⟨193, 81, 8, 1595375759586535173803913716530733326916549334536721432773⟩,
  ⟨193, 112, 8, 214762172195263951072718368293061436734757097853062087726⟩,
  ⟨229, 107, 7, 220774261992078465547643152572924666202818778563517462509503322096768⟩,
  ⟨229, 122, 7, 139246934473771666672151168540250592450446393649011792831213358288372⟩,
  ⟨241, 64, 7, 1415556542122984254336212337604236074634155450822877466225265702955411475⟩]

def l23_9 : List (Nat × Nat) := []

theorem a23_9 : (g23_9).all (G33.approved 23 9 11) = true := by decide +kernel

theorem s23_9_0 : G33.spanB (G33.checked g23_9 l23_9) 0 128 = true := by decide +kernel

theorem s23_9_128 : G33.spanB (G33.checked g23_9 l23_9) 128 128 = true := by decide +kernel

theorem s23_9_256 : G33.spanB (G33.checked g23_9 l23_9) 256 128 = true := by decide +kernel

theorem s23_9_384 : G33.spanB (G33.checked g23_9 l23_9) 384 128 = true := by decide +kernel

theorem s23_9_512 : G33.spanB (G33.checked g23_9 l23_9) 512 128 = true := by decide +kernel

theorem s23_9_640 : G33.spanB (G33.checked g23_9 l23_9) 640 128 = true := by decide +kernel

theorem s23_9_768 : G33.spanB (G33.checked g23_9 l23_9) 768 128 = true := by decide +kernel

theorem s23_9_896 : G33.spanB (G33.checked g23_9 l23_9) 896 128 = true := by decide +kernel

theorem s23_9_1024 : G33.spanB (G33.checked g23_9 l23_9) 1024 128 = true := by decide +kernel

theorem s23_9_1152 : G33.spanB (G33.checked g23_9 l23_9) 1152 128 = true := by decide +kernel

theorem s23_9_1280 : G33.spanB (G33.checked g23_9 l23_9) 1280 128 = true := by decide +kernel

theorem s23_9_1408 : G33.spanB (G33.checked g23_9 l23_9) 1408 128 = true := by decide +kernel

theorem s23_9_1536 : G33.spanB (G33.checked g23_9 l23_9) 1536 128 = true := by decide +kernel

theorem e23_9 : ∀ j, j < 1664 → G33.checked g23_9 l23_9 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s23_9_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s23_9_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s23_9_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s23_9_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s23_9_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s23_9_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s23_9_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s23_9_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s23_9_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s23_9_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s23_9_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s23_9_1408 (by omega) (by omega)
  exact G33.readSpan s23_9_1536 (by omega) (by omega)

theorem shut23_9 : G33.Shut 11 (23, 9) :=
  G33.finish (G33.packCert g23_9 a23_9 e23_9) (by
    intro t ht
    simp [l23_9] at ht)

def g23_10 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 68766995050⟩,
  ⟨37, 31, 10, 71613566275⟩,
  ⟨61, 11, 9, 226451025463193601⟩,
  ⟨61, 50, 9, 2186671777297472330⟩,
  ⟨73, 27, 9, 657538356078578828051⟩,
  ⟨73, 46, 9, 3394617775697303962242⟩,
  ⟨97, 22, 9, 43511998684271588259557345938⟩,
  ⟨97, 75, 9, 1245755740652270699663333040⟩,
  ⟨109, 33, 8, 163452713362502187848955859767878⟩,
  ⟨109, 76, 8, 96351141808699941631406766622232⟩,
  ⟨157, 28, 8, 5780515678649011860430789085476189247039213840⟩,
  ⟨157, 129, 8, 91433243333327859349338779594141128568107307542⟩,
  ⟨181, 19, 8, 596807117014708474637159070276292373413537809942409816⟩,
  ⟨181, 162, 8, 1704887018450613668933624926059640057052125476261363968⟩,
  ⟨193, 81, 8, 638498871393092776601832494085686576617623554818363854884⟩,
  ⟨193, 112, 8, 3019234997952893257560997378512209472269065289282716075016⟩,
  ⟨229, 107, 7, 88426153906322296035524366084510376846969192808546273061510491410459⟩,
  ⟨229, 122, 7, 76904623232294359936394433412472060668071054224395060378870328514688⟩]

def l23_10 : List (Nat × Nat) := []

theorem a23_10 : (g23_10).all (G33.approved 23 10 11) = true := by decide +kernel

theorem s23_10_0 : G33.spanB (G33.checked g23_10 l23_10) 0 128 = true := by decide +kernel

theorem s23_10_128 : G33.spanB (G33.checked g23_10 l23_10) 128 128 = true := by decide +kernel

theorem s23_10_256 : G33.spanB (G33.checked g23_10 l23_10) 256 128 = true := by decide +kernel

theorem s23_10_384 : G33.spanB (G33.checked g23_10 l23_10) 384 128 = true := by decide +kernel

theorem s23_10_512 : G33.spanB (G33.checked g23_10 l23_10) 512 128 = true := by decide +kernel

theorem s23_10_640 : G33.spanB (G33.checked g23_10 l23_10) 640 128 = true := by decide +kernel

theorem s23_10_768 : G33.spanB (G33.checked g23_10 l23_10) 768 128 = true := by decide +kernel

theorem s23_10_896 : G33.spanB (G33.checked g23_10 l23_10) 896 128 = true := by decide +kernel

theorem s23_10_1024 : G33.spanB (G33.checked g23_10 l23_10) 1024 128 = true := by decide +kernel

theorem s23_10_1152 : G33.spanB (G33.checked g23_10 l23_10) 1152 128 = true := by decide +kernel

theorem s23_10_1280 : G33.spanB (G33.checked g23_10 l23_10) 1280 128 = true := by decide +kernel

theorem s23_10_1408 : G33.spanB (G33.checked g23_10 l23_10) 1408 128 = true := by decide +kernel

theorem s23_10_1536 : G33.spanB (G33.checked g23_10 l23_10) 1536 128 = true := by decide +kernel

theorem e23_10 : ∀ j, j < 1664 → G33.checked g23_10 l23_10 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s23_10_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s23_10_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s23_10_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s23_10_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s23_10_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s23_10_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s23_10_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s23_10_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s23_10_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s23_10_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s23_10_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s23_10_1408 (by omega) (by omega)
  exact G33.readSpan s23_10_1536 (by omega) (by omega)

theorem shut23_10 : G33.Shut 11 (23, 10) :=
  G33.finish (G33.packCert g23_10 a23_10 e23_10) (by
    intro t ht
    simp [l23_10] at ht)

def g23_11 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 38836324496⟩,
  ⟨37, 31, 10, 64961474661⟩,
  ⟨61, 11, 9, 298751078958105122⟩,
  ⟨61, 50, 9, 1899391567901773945⟩,
  ⟨73, 27, 9, 4814652127975501103220⟩,
  ⟨73, 46, 9, 4429236336294633690828⟩,
  ⟨97, 22, 9, 54481471383953123584844139558⟩,
  ⟨97, 75, 9, 22418490548846215025273080376⟩,
  ⟨109, 33, 8, 187874816465361356768785197302114⟩,
  ⟨109, 76, 8, 451284697686327999375553054408742⟩,
  ⟨157, 28, 8, 115609167266492756478052353559248697174685704330⟩,
  ⟨157, 129, 8, 85664187336782294103337352207290614644667453515⟩,
  ⟨181, 19, 8, 3183150622141695949739475565360435169587541700151297⟩,
  ⟨181, 162, 8, 22507126359227935803102549485467240227159561698676801⟩,
  ⟨193, 81, 8, 516630621819349264866632957128366949143866149329100624132⟩,
  ⟨193, 112, 8, 4977548757669761021236463873924611941748748582537432993540⟩,
  ⟨229, 107, 7, 377620680223477234266257756379194114592264835742499503789640489895194⟩,
  ⟨229, 122, 7, 117136613561397141654203957484361893245731338609679953767082202972296⟩]

def l23_11 : List (Nat × Nat) := []

theorem a23_11 : (g23_11).all (G33.approved 23 11 11) = true := by decide +kernel

theorem s23_11_0 : G33.spanB (G33.checked g23_11 l23_11) 0 128 = true := by decide +kernel

theorem s23_11_128 : G33.spanB (G33.checked g23_11 l23_11) 128 128 = true := by decide +kernel

theorem s23_11_256 : G33.spanB (G33.checked g23_11 l23_11) 256 128 = true := by decide +kernel

theorem s23_11_384 : G33.spanB (G33.checked g23_11 l23_11) 384 128 = true := by decide +kernel

theorem s23_11_512 : G33.spanB (G33.checked g23_11 l23_11) 512 128 = true := by decide +kernel

theorem s23_11_640 : G33.spanB (G33.checked g23_11 l23_11) 640 128 = true := by decide +kernel

theorem s23_11_768 : G33.spanB (G33.checked g23_11 l23_11) 768 128 = true := by decide +kernel

theorem s23_11_896 : G33.spanB (G33.checked g23_11 l23_11) 896 128 = true := by decide +kernel

theorem s23_11_1024 : G33.spanB (G33.checked g23_11 l23_11) 1024 128 = true := by decide +kernel

theorem s23_11_1152 : G33.spanB (G33.checked g23_11 l23_11) 1152 128 = true := by decide +kernel

theorem s23_11_1280 : G33.spanB (G33.checked g23_11 l23_11) 1280 128 = true := by decide +kernel

theorem s23_11_1408 : G33.spanB (G33.checked g23_11 l23_11) 1408 128 = true := by decide +kernel

theorem s23_11_1536 : G33.spanB (G33.checked g23_11 l23_11) 1536 128 = true := by decide +kernel

theorem e23_11 : ∀ j, j < 1664 → G33.checked g23_11 l23_11 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s23_11_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s23_11_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s23_11_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s23_11_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s23_11_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s23_11_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s23_11_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s23_11_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s23_11_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s23_11_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s23_11_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s23_11_1408 (by omega) (by omega)
  exact G33.readSpan s23_11_1536 (by omega) (by omega)

theorem shut23_11 : G33.Shut 11 (23, 11) :=
  G33.finish (G33.packCert g23_11 a23_11 e23_11) (by
    intro t ht
    simp [l23_11] at ht)

def g23_12 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 996165284⟩,
  ⟨37, 31, 10, 46006609920⟩,
  ⟨61, 11, 9, 883277358914093651⟩,
  ⟨61, 50, 9, 227401621985423408⟩,
  ⟨73, 27, 9, 3793690925656793210940⟩,
  ⟨73, 46, 9, 5522498513125297529319⟩,
  ⟨97, 22, 9, 52634241268127122303295240880⟩,
  ⟨97, 75, 9, 45187490644878707223118759939⟩,
  ⟨109, 33, 8, 492571086474707018172565221574881⟩,
  ⟨109, 76, 8, 506501370916866443328265730147665⟩,
  ⟨157, 28, 8, 40026373914453883264181223530767422951972779905⟩,
  ⟨157, 129, 8, 97231500344276907375400523525151235598838750179⟩,
  ⟨181, 19, 8, 23945428371062118487277975908315623664705116288845958⟩,
  ⟨181, 162, 8, 1948977116969256282463160348723271297142050534746888240⟩,
  ⟨193, 81, 8, 883607526778122313092264319328957992630698328776717128344⟩,
  ⟨193, 112, 8, 7287415203670170517672745500114205383491827722436862809094⟩,
  ⟨229, 107, 7, 676623291843694711603231245667937879067212216970590418877253253398588⟩]

def l23_12 : List (Nat × Nat) := []

theorem a23_12 : (g23_12).all (G33.approved 23 12 11) = true := by decide +kernel

theorem s23_12_0 : G33.spanB (G33.checked g23_12 l23_12) 0 128 = true := by decide +kernel

theorem s23_12_128 : G33.spanB (G33.checked g23_12 l23_12) 128 128 = true := by decide +kernel

theorem s23_12_256 : G33.spanB (G33.checked g23_12 l23_12) 256 128 = true := by decide +kernel

theorem s23_12_384 : G33.spanB (G33.checked g23_12 l23_12) 384 128 = true := by decide +kernel

theorem s23_12_512 : G33.spanB (G33.checked g23_12 l23_12) 512 128 = true := by decide +kernel

theorem s23_12_640 : G33.spanB (G33.checked g23_12 l23_12) 640 128 = true := by decide +kernel

theorem s23_12_768 : G33.spanB (G33.checked g23_12 l23_12) 768 128 = true := by decide +kernel

theorem s23_12_896 : G33.spanB (G33.checked g23_12 l23_12) 896 128 = true := by decide +kernel

theorem s23_12_1024 : G33.spanB (G33.checked g23_12 l23_12) 1024 128 = true := by decide +kernel

theorem s23_12_1152 : G33.spanB (G33.checked g23_12 l23_12) 1152 128 = true := by decide +kernel

theorem s23_12_1280 : G33.spanB (G33.checked g23_12 l23_12) 1280 128 = true := by decide +kernel

theorem s23_12_1408 : G33.spanB (G33.checked g23_12 l23_12) 1408 128 = true := by decide +kernel

theorem s23_12_1536 : G33.spanB (G33.checked g23_12 l23_12) 1536 128 = true := by decide +kernel

theorem e23_12 : ∀ j, j < 1664 → G33.checked g23_12 l23_12 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s23_12_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s23_12_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s23_12_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s23_12_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s23_12_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s23_12_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s23_12_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s23_12_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s23_12_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s23_12_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s23_12_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s23_12_1408 (by omega) (by omega)
  exact G33.readSpan s23_12_1536 (by omega) (by omega)

theorem shut23_12 : G33.Shut 11 (23, 12) :=
  G33.finish (G33.packCert g23_12 a23_12 e23_12) (by
    intro t ht
    simp [l23_12] at ht)

def g23_13 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 43420090939⟩,
  ⟨37, 31, 10, 16743794376⟩,
  ⟨61, 11, 9, 669198516234592352⟩,
  ⟨61, 50, 9, 324260702448782214⟩,
  ⟨73, 27, 9, 7638467513223500274515⟩,
  ⟨73, 46, 9, 4836514934569817429824⟩,
  ⟨97, 22, 9, 50373750854901302928747594337⟩,
  ⟨97, 75, 9, 99170617689733078878650162567⟩,
  ⟨109, 33, 8, 111802857565338404018058686931137⟩,
  ⟨109, 76, 8, 206205250904079884900161323837448⟩,
  ⟨157, 28, 8, 124661799055870817995557045583525344538945436306⟩,
  ⟨157, 129, 8, 51447827469401498658749399391664859596070526241⟩,
  ⟨181, 19, 8, 1512036031007378957380625570760439415781803323029073176⟩,
  ⟨181, 162, 8, 817881584254918839478076315015198320519072300111432454⟩,
  ⟨193, 81, 8, 9145951794389680257493343372751961705489520105501277328288⟩,
  ⟨193, 112, 8, 1692392152110633498778711106202565119915729522739664478680⟩,
  ⟨229, 107, 7, 540098006485261875639504550226797174250194650012455260683049589813536⟩]

def l23_13 : List (Nat × Nat) := []

theorem a23_13 : (g23_13).all (G33.approved 23 13 11) = true := by decide +kernel

theorem s23_13_0 : G33.spanB (G33.checked g23_13 l23_13) 0 128 = true := by decide +kernel

theorem s23_13_128 : G33.spanB (G33.checked g23_13 l23_13) 128 128 = true := by decide +kernel

theorem s23_13_256 : G33.spanB (G33.checked g23_13 l23_13) 256 128 = true := by decide +kernel

theorem s23_13_384 : G33.spanB (G33.checked g23_13 l23_13) 384 128 = true := by decide +kernel

theorem s23_13_512 : G33.spanB (G33.checked g23_13 l23_13) 512 128 = true := by decide +kernel

theorem s23_13_640 : G33.spanB (G33.checked g23_13 l23_13) 640 128 = true := by decide +kernel

theorem s23_13_768 : G33.spanB (G33.checked g23_13 l23_13) 768 128 = true := by decide +kernel

theorem s23_13_896 : G33.spanB (G33.checked g23_13 l23_13) 896 128 = true := by decide +kernel

theorem s23_13_1024 : G33.spanB (G33.checked g23_13 l23_13) 1024 128 = true := by decide +kernel

theorem s23_13_1152 : G33.spanB (G33.checked g23_13 l23_13) 1152 128 = true := by decide +kernel

theorem s23_13_1280 : G33.spanB (G33.checked g23_13 l23_13) 1280 128 = true := by decide +kernel

theorem s23_13_1408 : G33.spanB (G33.checked g23_13 l23_13) 1408 128 = true := by decide +kernel

theorem s23_13_1536 : G33.spanB (G33.checked g23_13 l23_13) 1536 128 = true := by decide +kernel

theorem e23_13 : ∀ j, j < 1664 → G33.checked g23_13 l23_13 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s23_13_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s23_13_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s23_13_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s23_13_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s23_13_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s23_13_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s23_13_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s23_13_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s23_13_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s23_13_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s23_13_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s23_13_1408 (by omega) (by omega)
  exact G33.readSpan s23_13_1536 (by omega) (by omega)

theorem shut23_13 : G33.Shut 11 (23, 13) :=
  G33.finish (G33.packCert g23_13 a23_13 e23_13) (by
    intro t ht
    simp [l23_13] at ht)

def g23_14 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 51666259040⟩,
  ⟨37, 31, 10, 52078859674⟩,
  ⟨61, 11, 9, 12790083061022752⟩,
  ⟨61, 50, 9, 1788329137264658925⟩,
  ⟨73, 27, 9, 215192750293779493250⟩,
  ⟨73, 46, 9, 7108071833674472001593⟩,
  ⟨97, 22, 9, 49894846123303265566216842754⟩,
  ⟨97, 75, 9, 22903857121004596615316605584⟩,
  ⟨109, 33, 8, 334680199941382779427446386383384⟩,
  ⟨109, 76, 8, 7731163579137463670203572158854⟩,
  ⟨157, 28, 8, 23305237660184675610889387409380218455604723749⟩,
  ⟨157, 129, 8, 63897945229820063372796380673413857417999026180⟩,
  ⟨181, 19, 8, 769533410094924320745765851738650681084404411251163136⟩,
  ⟨181, 162, 8, 2032213830686732935622787376674034001235587488203215440⟩,
  ⟨193, 81, 8, 6333426932836344403005790149735012575068016990735764489749⟩,
  ⟨193, 112, 8, 3058930425181305775302469746936780819857099029052872416920⟩,
  ⟨229, 107, 7, 138232360730410665609683956874844445528923764024675779217200529547974⟩]

def l23_14 : List (Nat × Nat) := []

theorem a23_14 : (g23_14).all (G33.approved 23 14 11) = true := by decide +kernel

theorem s23_14_0 : G33.spanB (G33.checked g23_14 l23_14) 0 128 = true := by decide +kernel

theorem s23_14_128 : G33.spanB (G33.checked g23_14 l23_14) 128 128 = true := by decide +kernel

theorem s23_14_256 : G33.spanB (G33.checked g23_14 l23_14) 256 128 = true := by decide +kernel

theorem s23_14_384 : G33.spanB (G33.checked g23_14 l23_14) 384 128 = true := by decide +kernel

theorem s23_14_512 : G33.spanB (G33.checked g23_14 l23_14) 512 128 = true := by decide +kernel

theorem s23_14_640 : G33.spanB (G33.checked g23_14 l23_14) 640 128 = true := by decide +kernel

theorem s23_14_768 : G33.spanB (G33.checked g23_14 l23_14) 768 128 = true := by decide +kernel

theorem s23_14_896 : G33.spanB (G33.checked g23_14 l23_14) 896 128 = true := by decide +kernel

theorem s23_14_1024 : G33.spanB (G33.checked g23_14 l23_14) 1024 128 = true := by decide +kernel

theorem s23_14_1152 : G33.spanB (G33.checked g23_14 l23_14) 1152 128 = true := by decide +kernel

theorem s23_14_1280 : G33.spanB (G33.checked g23_14 l23_14) 1280 128 = true := by decide +kernel

theorem s23_14_1408 : G33.spanB (G33.checked g23_14 l23_14) 1408 128 = true := by decide +kernel

theorem s23_14_1536 : G33.spanB (G33.checked g23_14 l23_14) 1536 128 = true := by decide +kernel

theorem e23_14 : ∀ j, j < 1664 → G33.checked g23_14 l23_14 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s23_14_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s23_14_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s23_14_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s23_14_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s23_14_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s23_14_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s23_14_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s23_14_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s23_14_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s23_14_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s23_14_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s23_14_1408 (by omega) (by omega)
  exact G33.readSpan s23_14_1536 (by omega) (by omega)

theorem shut23_14 : G33.Shut 11 (23, 14) :=
  G33.finish (G33.packCert g23_14 a23_14 e23_14) (by
    intro t ht
    simp [l23_14] at ht)

def g23_15 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 112495597832⟩,
  ⟨37, 31, 10, 13043770690⟩,
  ⟨61, 11, 9, 468520613507764870⟩,
  ⟨61, 50, 9, 193080340280382629⟩,
  ⟨73, 27, 9, 2068636702444840593927⟩,
  ⟨73, 46, 9, 153054368656534031105⟩,
  ⟨97, 22, 9, 23329864984186832636912943184⟩,
  ⟨97, 75, 9, 28359098631189663360118506112⟩,
  ⟨109, 33, 8, 238793683348706957236184988074759⟩,
  ⟨109, 76, 8, 387026203330745492358455927798⟩,
  ⟨157, 28, 8, 94582535533885958144116809533468999156961253407⟩,
  ⟨157, 129, 8, 103632829174139907899781660920072638857449216036⟩,
  ⟨181, 19, 8, 1015763598323292723856672349682899186243488488468460302⟩,
  ⟨181, 162, 8, 395657909170431588809173223572044970816381333820147922⟩,
  ⟨193, 81, 8, 35999113512425496275379812610112742159802284917794567808⟩,
  ⟨193, 112, 8, 9268925336241114564280411846173900039592697952037888872530⟩,
  ⟨229, 107, 7, 109722965197672814494876105248131978612574393268530581895848994686144⟩,
  ⟨229, 122, 7, 1158589532862760707953884640169769562321691109481680492930398037063⟩]

def l23_15 : List (Nat × Nat) := []

theorem a23_15 : (g23_15).all (G33.approved 23 15 11) = true := by decide +kernel

theorem s23_15_0 : G33.spanB (G33.checked g23_15 l23_15) 0 128 = true := by decide +kernel

theorem s23_15_128 : G33.spanB (G33.checked g23_15 l23_15) 128 128 = true := by decide +kernel

theorem s23_15_256 : G33.spanB (G33.checked g23_15 l23_15) 256 128 = true := by decide +kernel

theorem s23_15_384 : G33.spanB (G33.checked g23_15 l23_15) 384 128 = true := by decide +kernel

theorem s23_15_512 : G33.spanB (G33.checked g23_15 l23_15) 512 128 = true := by decide +kernel

theorem s23_15_640 : G33.spanB (G33.checked g23_15 l23_15) 640 128 = true := by decide +kernel

theorem s23_15_768 : G33.spanB (G33.checked g23_15 l23_15) 768 128 = true := by decide +kernel

theorem s23_15_896 : G33.spanB (G33.checked g23_15 l23_15) 896 128 = true := by decide +kernel

theorem s23_15_1024 : G33.spanB (G33.checked g23_15 l23_15) 1024 128 = true := by decide +kernel

theorem s23_15_1152 : G33.spanB (G33.checked g23_15 l23_15) 1152 128 = true := by decide +kernel

theorem s23_15_1280 : G33.spanB (G33.checked g23_15 l23_15) 1280 128 = true := by decide +kernel

theorem s23_15_1408 : G33.spanB (G33.checked g23_15 l23_15) 1408 128 = true := by decide +kernel

theorem s23_15_1536 : G33.spanB (G33.checked g23_15 l23_15) 1536 128 = true := by decide +kernel

theorem e23_15 : ∀ j, j < 1664 → G33.checked g23_15 l23_15 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s23_15_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s23_15_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s23_15_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s23_15_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s23_15_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s23_15_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s23_15_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s23_15_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s23_15_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s23_15_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s23_15_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s23_15_1408 (by omega) (by omega)
  exact G33.readSpan s23_15_1536 (by omega) (by omega)

theorem shut23_15 : G33.Shut 11 (23, 15) :=
  G33.finish (G33.packCert g23_15 a23_15 e23_15) (by
    intro t ht
    simp [l23_15] at ht)

end QEG
