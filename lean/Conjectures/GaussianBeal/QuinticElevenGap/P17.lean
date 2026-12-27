import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 18+1i, 18+2i, 18+3i, 18+4i, 18+5i, 18+6i, 18+7i, 18+8i, 18+9i, 18+10i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g18_1 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 96276644108⟩,
  ⟨37, 31, 10, 86711124⟩,
  ⟨61, 11, 9, 1935033886583836892⟩,
  ⟨61, 50, 9, 38299706551699844⟩,
  ⟨73, 27, 9, 3394617775697303962242⟩,
  ⟨73, 46, 9, 5522498513125297529319⟩,
  ⟨97, 22, 9, 49894846123303265566216842754⟩,
  ⟨97, 75, 9, 52634241268127122303295240880⟩,
  ⟨109, 33, 8, 208081685603178895503005664149520⟩,
  ⟨109, 76, 8, 46933154005087037193667078863360⟩,
  ⟨157, 28, 8, 84432191300529050790456142222058619865245346273⟩,
  ⟨157, 129, 8, 48978600160710572202871745935884836333014025288⟩,
  ⟨181, 19, 8, 428647848055086819141298695359707265553218988117465172⟩,
  ⟨181, 162, 8, 2390081548926884939676421991822030962138771132126613985⟩,
  ⟨193, 81, 8, 1594571924638045708417998247802623241389784435123497815265⟩,
  ⟨193, 112, 8, 11184179023820482385353691666060568231328391688362501710984⟩,
  ⟨229, 107, 7, 629415332532914402006227834504648439284262341750340936957308324241⟩,
  ⟨229, 122, 7, 129749697030043873392006418505513825911323235099478220105931440541706⟩]

def l18_1 : List (Nat × Nat) := []

theorem a18_1 : (g18_1).all (G33.approved 18 1 11) = true := by decide +kernel

theorem s18_1_0 : G33.spanB (G33.checked g18_1 l18_1) 0 128 = true := by decide +kernel

theorem s18_1_128 : G33.spanB (G33.checked g18_1 l18_1) 128 128 = true := by decide +kernel

theorem s18_1_256 : G33.spanB (G33.checked g18_1 l18_1) 256 128 = true := by decide +kernel

theorem s18_1_384 : G33.spanB (G33.checked g18_1 l18_1) 384 128 = true := by decide +kernel

theorem s18_1_512 : G33.spanB (G33.checked g18_1 l18_1) 512 128 = true := by decide +kernel

theorem s18_1_640 : G33.spanB (G33.checked g18_1 l18_1) 640 128 = true := by decide +kernel

theorem s18_1_768 : G33.spanB (G33.checked g18_1 l18_1) 768 128 = true := by decide +kernel

theorem s18_1_896 : G33.spanB (G33.checked g18_1 l18_1) 896 128 = true := by decide +kernel

theorem s18_1_1024 : G33.spanB (G33.checked g18_1 l18_1) 1024 128 = true := by decide +kernel

theorem s18_1_1152 : G33.spanB (G33.checked g18_1 l18_1) 1152 128 = true := by decide +kernel

theorem s18_1_1280 : G33.spanB (G33.checked g18_1 l18_1) 1280 128 = true := by decide +kernel

theorem s18_1_1408 : G33.spanB (G33.checked g18_1 l18_1) 1408 128 = true := by decide +kernel

theorem s18_1_1536 : G33.spanB (G33.checked g18_1 l18_1) 1536 128 = true := by decide +kernel

theorem e18_1 : ∀ j, j < 1664 → G33.checked g18_1 l18_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s18_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s18_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s18_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s18_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s18_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s18_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s18_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s18_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s18_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s18_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s18_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s18_1_1408 (by omega) (by omega)
  exact G33.readSpan s18_1_1536 (by omega) (by omega)

theorem shut18_1 : G33.Shut 11 (18, 1) :=
  G33.finish (G33.packCert g18_1 a18_1 e18_1) (by
    intro t ht
    simp [l18_1] at ht)

def g18_2 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 71555327024⟩,
  ⟨37, 31, 10, 40863007037⟩,
  ⟨61, 11, 9, 921013671251281606⟩,
  ⟨61, 50, 9, 703134456154546388⟩,
  ⟨73, 27, 9, 5368146953049295984401⟩,
  ⟨73, 46, 9, 4836514934569817429824⟩,
  ⟨97, 22, 9, 23329864984186832636912943184⟩,
  ⟨97, 75, 9, 54481471383953123584844139558⟩,
  ⟨109, 33, 8, 336244874813032752188755113214258⟩,
  ⟨109, 76, 8, 182690666163166435055457536868676⟩,
  ⟨157, 28, 8, 103632829174139907899781660920072638857449216036⟩,
  ⟨157, 129, 8, 114363099789032209097706909210143519880860738646⟩,
  ⟨181, 19, 8, 269430912559847375175267000478038098439732366306982313⟩,
  ⟨181, 162, 8, 1425306250491632052727574493533623825419496433215646168⟩,
  ⟨193, 81, 8, 541798284057908554117654925710669428966020250357580906599⟩,
  ⟨193, 112, 8, 1646373153187566586321279369289237720475051084777770722386⟩,
  ⟨229, 107, 7, 14476893883318961303402045863464989215882643572002659028970740733200⟩]

def l18_2 : List (Nat × Nat) := []

theorem a18_2 : (g18_2).all (G33.approved 18 2 11) = true := by decide +kernel

theorem s18_2_0 : G33.spanB (G33.checked g18_2 l18_2) 0 128 = true := by decide +kernel

theorem s18_2_128 : G33.spanB (G33.checked g18_2 l18_2) 128 128 = true := by decide +kernel

theorem s18_2_256 : G33.spanB (G33.checked g18_2 l18_2) 256 128 = true := by decide +kernel

theorem s18_2_384 : G33.spanB (G33.checked g18_2 l18_2) 384 128 = true := by decide +kernel

theorem s18_2_512 : G33.spanB (G33.checked g18_2 l18_2) 512 128 = true := by decide +kernel

theorem s18_2_640 : G33.spanB (G33.checked g18_2 l18_2) 640 128 = true := by decide +kernel

theorem s18_2_768 : G33.spanB (G33.checked g18_2 l18_2) 768 128 = true := by decide +kernel

theorem s18_2_896 : G33.spanB (G33.checked g18_2 l18_2) 896 128 = true := by decide +kernel

theorem s18_2_1024 : G33.spanB (G33.checked g18_2 l18_2) 1024 128 = true := by decide +kernel

theorem s18_2_1152 : G33.spanB (G33.checked g18_2 l18_2) 1152 128 = true := by decide +kernel

theorem s18_2_1280 : G33.spanB (G33.checked g18_2 l18_2) 1280 128 = true := by decide +kernel

theorem s18_2_1408 : G33.spanB (G33.checked g18_2 l18_2) 1408 128 = true := by decide +kernel

theorem s18_2_1536 : G33.spanB (G33.checked g18_2 l18_2) 1536 128 = true := by decide +kernel

theorem e18_2 : ∀ j, j < 1664 → G33.checked g18_2 l18_2 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s18_2_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s18_2_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s18_2_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s18_2_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s18_2_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s18_2_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s18_2_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s18_2_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s18_2_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s18_2_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s18_2_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s18_2_1408 (by omega) (by omega)
  exact G33.readSpan s18_2_1536 (by omega) (by omega)

theorem shut18_2 : G33.Shut 11 (18, 2) :=
  G33.finish (G33.packCert g18_2 a18_2 e18_2) (by
    intro t ht
    simp [l18_2] at ht)

def g18_3 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 104258352273⟩,
  ⟨37, 31, 10, 71613566275⟩,
  ⟨61, 11, 9, 38299293966401668⟩,
  ⟨61, 50, 9, 1764877223814909272⟩,
  ⟨73, 27, 9, 7683623140011668966528⟩,
  ⟨73, 46, 9, 7108071833674472001593⟩,
  ⟨97, 22, 9, 50143388594986066453230805764⟩,
  ⟨97, 75, 9, 43511998684271588259557345938⟩,
  ⟨109, 33, 8, 83670597992894213152881155074425⟩,
  ⟨109, 76, 8, 163247189732901579739091899412482⟩,
  ⟨157, 28, 8, 63897945229820063372796380673413857417999026180⟩,
  ⟨157, 129, 8, 2857656105944822636613012456492066598721195426⟩,
  ⟨181, 19, 8, 1944543462224120279229943634319303714696395027375882384⟩,
  ⟨181, 162, 8, 317615300816154058805110950499013319367190954015748106⟩,
  ⟨193, 81, 8, 2520578293332768275256483617771377409939372339336064282925⟩,
  ⟨193, 112, 8, 9656306152673759542483706051504056017605152948789871446480⟩,
  ⟨229, 107, 7, 402935523718972399989633778703226650681374604145712792893550093669452⟩,
  ⟨229, 122, 7, 457842728312238039966228726743284153506576537105707636056295519974926⟩]

def l18_3 : List (Nat × Nat) := []

theorem a18_3 : (g18_3).all (G33.approved 18 3 11) = true := by decide +kernel

theorem s18_3_0 : G33.spanB (G33.checked g18_3 l18_3) 0 128 = true := by decide +kernel

theorem s18_3_128 : G33.spanB (G33.checked g18_3 l18_3) 128 128 = true := by decide +kernel

theorem s18_3_256 : G33.spanB (G33.checked g18_3 l18_3) 256 128 = true := by decide +kernel

theorem s18_3_384 : G33.spanB (G33.checked g18_3 l18_3) 384 128 = true := by decide +kernel

theorem s18_3_512 : G33.spanB (G33.checked g18_3 l18_3) 512 128 = true := by decide +kernel

theorem s18_3_640 : G33.spanB (G33.checked g18_3 l18_3) 640 128 = true := by decide +kernel

theorem s18_3_768 : G33.spanB (G33.checked g18_3 l18_3) 768 128 = true := by decide +kernel

theorem s18_3_896 : G33.spanB (G33.checked g18_3 l18_3) 896 128 = true := by decide +kernel

theorem s18_3_1024 : G33.spanB (G33.checked g18_3 l18_3) 1024 128 = true := by decide +kernel

theorem s18_3_1152 : G33.spanB (G33.checked g18_3 l18_3) 1152 128 = true := by decide +kernel

theorem s18_3_1280 : G33.spanB (G33.checked g18_3 l18_3) 1280 128 = true := by decide +kernel

theorem s18_3_1408 : G33.spanB (G33.checked g18_3 l18_3) 1408 128 = true := by decide +kernel

theorem s18_3_1536 : G33.spanB (G33.checked g18_3 l18_3) 1536 128 = true := by decide +kernel

theorem e18_3 : ∀ j, j < 1664 → G33.checked g18_3 l18_3 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s18_3_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s18_3_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s18_3_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s18_3_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s18_3_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s18_3_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s18_3_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s18_3_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s18_3_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s18_3_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s18_3_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s18_3_1408 (by omega) (by omega)
  exact G33.readSpan s18_3_1536 (by omega) (by omega)

theorem shut18_3 : G33.Shut 11 (18, 3) :=
  G33.finish (G33.packCert g18_3 a18_3 e18_3) (by
    intro t ht
    simp [l18_3] at ht)

def g18_4 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 29356015634⟩,
  ⟨37, 31, 10, 64961474661⟩,
  ⟨61, 11, 9, 882714377284879939⟩,
  ⟨61, 50, 9, 2186671777297472330⟩,
  ⟨73, 27, 9, 907479021627943821580⟩,
  ⟨73, 46, 9, 153054368656534031105⟩,
  ⟨97, 22, 9, 56075434448839902036503301730⟩,
  ⟨97, 75, 9, 1407690537185491805625159889⟩,
  ⟨109, 33, 8, 94768049934157039347237984145417⟩,
  ⟨109, 76, 8, 165609965215303046218118834755920⟩,
  ⟨157, 28, 8, 51447827469401498658749399391664859596070526241⟩,
  ⟨157, 129, 8, 1439584970372340697326680165250308280678257546⟩,
  ⟨181, 19, 8, 54235642428971553298404485607279390686091494160358656⟩,
  ⟨181, 162, 8, 1181222343964627519038317696283618805249520893348810800⟩,
  ⟨193, 81, 8, 846477127991241972492447079224448819082793573590184935924⟩,
  ⟨193, 112, 8, 35999113512425496275379812610112742159802284917794567808⟩,
  ⟨229, 107, 7, 505514838631721866616917939228302364803850549942535269281768445968394⟩,
  ⟨229, 122, 7, 284873931877276649769627708380546774384153809079865737666132967248388⟩,
  ⟨241, 64, 7, 2653788870477812486790160028825688080367642473508637291009050255048835595⟩]

def l18_4 : List (Nat × Nat) := []

theorem a18_4 : (g18_4).all (G33.approved 18 4 11) = true := by decide +kernel

theorem s18_4_0 : G33.spanB (G33.checked g18_4 l18_4) 0 128 = true := by decide +kernel

theorem s18_4_128 : G33.spanB (G33.checked g18_4 l18_4) 128 128 = true := by decide +kernel

theorem s18_4_256 : G33.spanB (G33.checked g18_4 l18_4) 256 128 = true := by decide +kernel

theorem s18_4_384 : G33.spanB (G33.checked g18_4 l18_4) 384 128 = true := by decide +kernel

theorem s18_4_512 : G33.spanB (G33.checked g18_4 l18_4) 512 128 = true := by decide +kernel

theorem s18_4_640 : G33.spanB (G33.checked g18_4 l18_4) 640 128 = true := by decide +kernel

theorem s18_4_768 : G33.spanB (G33.checked g18_4 l18_4) 768 128 = true := by decide +kernel

theorem s18_4_896 : G33.spanB (G33.checked g18_4 l18_4) 896 128 = true := by decide +kernel

theorem s18_4_1024 : G33.spanB (G33.checked g18_4 l18_4) 1024 128 = true := by decide +kernel

theorem s18_4_1152 : G33.spanB (G33.checked g18_4 l18_4) 1152 128 = true := by decide +kernel

theorem s18_4_1280 : G33.spanB (G33.checked g18_4 l18_4) 1280 128 = true := by decide +kernel

theorem s18_4_1408 : G33.spanB (G33.checked g18_4 l18_4) 1408 128 = true := by decide +kernel

theorem s18_4_1536 : G33.spanB (G33.checked g18_4 l18_4) 1536 128 = true := by decide +kernel

theorem e18_4 : ∀ j, j < 1664 → G33.checked g18_4 l18_4 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s18_4_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s18_4_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s18_4_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s18_4_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s18_4_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s18_4_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s18_4_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s18_4_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s18_4_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s18_4_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s18_4_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s18_4_1408 (by omega) (by omega)
  exact G33.readSpan s18_4_1536 (by omega) (by omega)

theorem shut18_4 : G33.Shut 11 (18, 4) :=
  G33.finish (G33.packCert g18_4 a18_4 e18_4) (by
    intro t ht
    simp [l18_4] at ht)

def g18_5 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 18260110379⟩,
  ⟨37, 31, 10, 46006609920⟩,
  ⟨61, 11, 9, 950596522229808⟩,
  ⟨61, 50, 9, 1899391567901773945⟩,
  ⟨73, 27, 9, 1372442859284095565859⟩,
  ⟨73, 46, 9, 3551635395061923993860⟩,
  ⟨97, 22, 9, 50238520734370324090439862790⟩,
  ⟨97, 75, 9, 11663419868496300269275219434⟩,
  ⟨109, 33, 8, 93274004336369293244742506709192⟩,
  ⟨109, 76, 8, 144536968535114454138942629995073⟩,
  ⟨157, 28, 8, 97231500344276907375400523525151235598838750179⟩,
  ⟨157, 129, 8, 34361209341847682697703571090245265348172481838⟩,
  ⟨181, 19, 8, 2161605545153936234349178269309810540449399303205614911⟩,
  ⟨181, 162, 8, 1356310057699442766838507228322282509197662717093749854⟩,
  ⟨193, 81, 8, 4735803821543852518026164792083726434666470991305862972674⟩,
  ⟨193, 112, 8, 6333426932836344403005790149735012575068016990735764489749⟩,
  ⟨229, 107, 7, 479186358618494073149132428986434720426463541427272141620623824127864⟩,
  ⟨229, 122, 7, 784847465780376525846248837767138783034651273832676735348883271258504⟩,
  ⟨241, 64, 7, 2782404060657106416216564483561782908320378749762344423448480552675665252⟩]

def l18_5 : List (Nat × Nat) := []

theorem a18_5 : (g18_5).all (G33.approved 18 5 11) = true := by decide +kernel

theorem s18_5_0 : G33.spanB (G33.checked g18_5 l18_5) 0 128 = true := by decide +kernel

theorem s18_5_128 : G33.spanB (G33.checked g18_5 l18_5) 128 128 = true := by decide +kernel

theorem s18_5_256 : G33.spanB (G33.checked g18_5 l18_5) 256 128 = true := by decide +kernel

theorem s18_5_384 : G33.spanB (G33.checked g18_5 l18_5) 384 128 = true := by decide +kernel

theorem s18_5_512 : G33.spanB (G33.checked g18_5 l18_5) 512 128 = true := by decide +kernel

theorem s18_5_640 : G33.spanB (G33.checked g18_5 l18_5) 640 128 = true := by decide +kernel

theorem s18_5_768 : G33.spanB (G33.checked g18_5 l18_5) 768 128 = true := by decide +kernel

theorem s18_5_896 : G33.spanB (G33.checked g18_5 l18_5) 896 128 = true := by decide +kernel

theorem s18_5_1024 : G33.spanB (G33.checked g18_5 l18_5) 1024 128 = true := by decide +kernel

theorem s18_5_1152 : G33.spanB (G33.checked g18_5 l18_5) 1152 128 = true := by decide +kernel

theorem s18_5_1280 : G33.spanB (G33.checked g18_5 l18_5) 1280 128 = true := by decide +kernel

theorem s18_5_1408 : G33.spanB (G33.checked g18_5 l18_5) 1408 128 = true := by decide +kernel

theorem s18_5_1536 : G33.spanB (G33.checked g18_5 l18_5) 1536 128 = true := by decide +kernel

theorem e18_5 : ∀ j, j < 1664 → G33.checked g18_5 l18_5 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s18_5_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s18_5_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s18_5_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s18_5_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s18_5_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s18_5_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s18_5_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s18_5_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s18_5_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s18_5_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s18_5_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s18_5_1408 (by omega) (by omega)
  exact G33.readSpan s18_5_1536 (by omega) (by omega)

theorem shut18_5 : G33.Shut 11 (18, 5) :=
  G33.finish (G33.packCert g18_5 a18_5 e18_5) (by
    intro t ht
    simp [l18_5] at ht)

def g18_6 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 36777329870⟩,
  ⟨37, 31, 10, 16743794376⟩,
  ⟨61, 11, 9, 955159924716972899⟩,
  ⟨61, 50, 9, 227401621985423408⟩,
  ⟨73, 27, 9, 667438373662504325570⟩,
  ⟨73, 46, 9, 376007390538536519682⟩,
  ⟨97, 22, 9, 27971407857486238550571828394⟩,
  ⟨97, 75, 9, 3880077524239547239233259908⟩,
  ⟨109, 33, 8, 203040119791100419818609037750665⟩,
  ⟨109, 76, 8, 11558696226195661618262321561913⟩,
  ⟨157, 28, 8, 85664187336782294103337352207290614644667453515⟩,
  ⟨157, 129, 8, 11685957994303785874230848384937286891078356001⟩,
  ⟨181, 19, 8, 1940717558308754276076055025450811572816259999962056369⟩,
  ⟨181, 162, 8, 815087113900808669885368699561313249892028171818978084⟩,
  ⟨193, 81, 8, 2208493821236216854274588704261555292904927079074136657924⟩,
  ⟨193, 112, 8, 9145951794389680257493343372751961705489520105501277328288⟩,
  ⟨229, 107, 7, 444857886058257352463678391658796716945826938820632359970413145014433⟩,
  ⟨229, 122, 7, 54005137582642759127883750644539841564546611316768709427160032961106⟩,
  ⟨241, 64, 7, 402162268899363589244067565965665818856830370394713839472241690624726146⟩]

def l18_6 : List (Nat × Nat) := []

theorem a18_6 : (g18_6).all (G33.approved 18 6 11) = true := by decide +kernel

theorem s18_6_0 : G33.spanB (G33.checked g18_6 l18_6) 0 128 = true := by decide +kernel

theorem s18_6_128 : G33.spanB (G33.checked g18_6 l18_6) 128 128 = true := by decide +kernel

theorem s18_6_256 : G33.spanB (G33.checked g18_6 l18_6) 256 128 = true := by decide +kernel

theorem s18_6_384 : G33.spanB (G33.checked g18_6 l18_6) 384 128 = true := by decide +kernel

theorem s18_6_512 : G33.spanB (G33.checked g18_6 l18_6) 512 128 = true := by decide +kernel

theorem s18_6_640 : G33.spanB (G33.checked g18_6 l18_6) 640 128 = true := by decide +kernel

theorem s18_6_768 : G33.spanB (G33.checked g18_6 l18_6) 768 128 = true := by decide +kernel

theorem s18_6_896 : G33.spanB (G33.checked g18_6 l18_6) 896 128 = true := by decide +kernel

theorem s18_6_1024 : G33.spanB (G33.checked g18_6 l18_6) 1024 128 = true := by decide +kernel

theorem s18_6_1152 : G33.spanB (G33.checked g18_6 l18_6) 1152 128 = true := by decide +kernel

theorem s18_6_1280 : G33.spanB (G33.checked g18_6 l18_6) 1280 128 = true := by decide +kernel

theorem s18_6_1408 : G33.spanB (G33.checked g18_6 l18_6) 1408 128 = true := by decide +kernel

theorem s18_6_1536 : G33.spanB (G33.checked g18_6 l18_6) 1536 128 = true := by decide +kernel

theorem e18_6 : ∀ j, j < 1664 → G33.checked g18_6 l18_6 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s18_6_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s18_6_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s18_6_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s18_6_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s18_6_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s18_6_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s18_6_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s18_6_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s18_6_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s18_6_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s18_6_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s18_6_1408 (by omega) (by omega)
  exact G33.readSpan s18_6_1536 (by omega) (by omega)

theorem shut18_6 : G33.Shut 11 (18, 6) :=
  G33.finish (G33.packCert g18_6 a18_6 e18_6) (by
    intro t ht
    simp [l18_6] at ht)

def g18_7 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 1393975625⟩,
  ⟨37, 31, 10, 52078859674⟩,
  ⟨61, 11, 9, 288618383766719267⟩,
  ⟨61, 50, 9, 324260702448782214⟩,
  ⟨73, 27, 9, 4178775910927485927952⟩,
  ⟨73, 46, 9, 643240874749110788352⟩,
  ⟨97, 22, 9, 32211455536192159187886633⟩,
  ⟨97, 75, 9, 24784922938697845911251543170⟩,
  ⟨109, 33, 8, 63125421453005259892399314375718⟩,
  ⟨109, 76, 8, 53727217064463888612655575110916⟩,
  ⟨157, 28, 8, 91433243333327859349338779594141128568107307542⟩,
  ⟨157, 129, 8, 113657264293258176742296143962929966058993844240⟩,
  ⟨181, 19, 8, 1647031066376601586481561332022558236661581743269943909⟩,
  ⟨181, 162, 8, 1584902295362757877618483939999803131719461637202543876⟩,
  ⟨193, 81, 8, 1002301545606145455651693132417735695869604662917448664642⟩,
  ⟨193, 112, 8, 883607526778122313092264319328957992630698328776717128344⟩,
  ⟨229, 107, 7, 388866045263679173520008345857293622110987707209174612682689849332224⟩,
  ⟨229, 122, 7, 485322138526533062736084904833987358166214735873780912912810911699997⟩,
  ⟨241, 64, 7, 1413098437567146961128177523524106632196546181142892954937760880359865636⟩]

def l18_7 : List (Nat × Nat) := []

theorem a18_7 : (g18_7).all (G33.approved 18 7 11) = true := by decide +kernel

theorem s18_7_0 : G33.spanB (G33.checked g18_7 l18_7) 0 128 = true := by decide +kernel

theorem s18_7_128 : G33.spanB (G33.checked g18_7 l18_7) 128 128 = true := by decide +kernel

theorem s18_7_256 : G33.spanB (G33.checked g18_7 l18_7) 256 128 = true := by decide +kernel

theorem s18_7_384 : G33.spanB (G33.checked g18_7 l18_7) 384 128 = true := by decide +kernel

theorem s18_7_512 : G33.spanB (G33.checked g18_7 l18_7) 512 128 = true := by decide +kernel

theorem s18_7_640 : G33.spanB (G33.checked g18_7 l18_7) 640 128 = true := by decide +kernel

theorem s18_7_768 : G33.spanB (G33.checked g18_7 l18_7) 768 128 = true := by decide +kernel

theorem s18_7_896 : G33.spanB (G33.checked g18_7 l18_7) 896 128 = true := by decide +kernel

theorem s18_7_1024 : G33.spanB (G33.checked g18_7 l18_7) 1024 128 = true := by decide +kernel

theorem s18_7_1152 : G33.spanB (G33.checked g18_7 l18_7) 1152 128 = true := by decide +kernel

theorem s18_7_1280 : G33.spanB (G33.checked g18_7 l18_7) 1280 128 = true := by decide +kernel

theorem s18_7_1408 : G33.spanB (G33.checked g18_7 l18_7) 1408 128 = true := by decide +kernel

theorem s18_7_1536 : G33.spanB (G33.checked g18_7 l18_7) 1536 128 = true := by decide +kernel

theorem e18_7 : ∀ j, j < 1664 → G33.checked g18_7 l18_7 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s18_7_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s18_7_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s18_7_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s18_7_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s18_7_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s18_7_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s18_7_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s18_7_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s18_7_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s18_7_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s18_7_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s18_7_1408 (by omega) (by omega)
  exact G33.readSpan s18_7_1536 (by omega) (by omega)

theorem shut18_7 : G33.Shut 11 (18, 7) :=
  G33.finish (G33.packCert g18_7 a18_7 e18_7) (by
    intro t ht
    simp [l18_7] at ht)

def g18_8 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 10742514593⟩,
  ⟨37, 31, 10, 13043770690⟩,
  ⟨61, 11, 9, 1373745221078200328⟩,
  ⟨61, 50, 9, 1788329137264658925⟩,
  ⟨73, 27, 9, 1435640605801000896612⟩,
  ⟨73, 46, 9, 1560408641527979714227⟩,
  ⟨97, 22, 9, 79886915695334382210901610755⟩,
  ⟨97, 75, 9, 91803207086048836858889118804⟩,
  ⟨109, 33, 8, 83072026981828461281936474768931⟩,
  ⟨109, 76, 8, 324803369488570788625938003758084⟩,
  ⟨157, 28, 8, 3083814231669728481155921124055361615852212268⟩,
  ⟨157, 129, 8, 24101838073648755631836070427167038994877939271⟩,
  ⟨181, 19, 8, 342310225503285388941857261554363593192032877315226376⟩,
  ⟨181, 162, 8, 1700126005797885147025764994007280941141257028996170016⟩,
  ⟨193, 81, 8, 819415953342193991267431132698788734856868609345651966529⟩,
  ⟨193, 112, 8, 516630621819349264866632957128366949143866149329100624132⟩]

def l18_8 : List (Nat × Nat) := []

theorem a18_8 : (g18_8).all (G33.approved 18 8 11) = true := by decide +kernel

theorem s18_8_0 : G33.spanB (G33.checked g18_8 l18_8) 0 128 = true := by decide +kernel

theorem s18_8_128 : G33.spanB (G33.checked g18_8 l18_8) 128 128 = true := by decide +kernel

theorem s18_8_256 : G33.spanB (G33.checked g18_8 l18_8) 256 128 = true := by decide +kernel

theorem s18_8_384 : G33.spanB (G33.checked g18_8 l18_8) 384 128 = true := by decide +kernel

theorem s18_8_512 : G33.spanB (G33.checked g18_8 l18_8) 512 128 = true := by decide +kernel

theorem s18_8_640 : G33.spanB (G33.checked g18_8 l18_8) 640 128 = true := by decide +kernel

theorem s18_8_768 : G33.spanB (G33.checked g18_8 l18_8) 768 128 = true := by decide +kernel

theorem s18_8_896 : G33.spanB (G33.checked g18_8 l18_8) 896 128 = true := by decide +kernel

theorem s18_8_1024 : G33.spanB (G33.checked g18_8 l18_8) 1024 128 = true := by decide +kernel

theorem s18_8_1152 : G33.spanB (G33.checked g18_8 l18_8) 1152 128 = true := by decide +kernel

theorem s18_8_1280 : G33.spanB (G33.checked g18_8 l18_8) 1280 128 = true := by decide +kernel

theorem s18_8_1408 : G33.spanB (G33.checked g18_8 l18_8) 1408 128 = true := by decide +kernel

theorem s18_8_1536 : G33.spanB (G33.checked g18_8 l18_8) 1536 128 = true := by decide +kernel

theorem e18_8 : ∀ j, j < 1664 → G33.checked g18_8 l18_8 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s18_8_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s18_8_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s18_8_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s18_8_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s18_8_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s18_8_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s18_8_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s18_8_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s18_8_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s18_8_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s18_8_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s18_8_1408 (by omega) (by omega)
  exact G33.readSpan s18_8_1536 (by omega) (by omega)

theorem shut18_8 : G33.Shut 11 (18, 8) :=
  G33.finish (G33.packCert g18_8 a18_8 e18_8) (by
    intro t ht
    simp [l18_8] at ht)

def g18_9 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 17822688022⟩,
  ⟨37, 31, 10, 9848526983⟩,
  ⟨61, 11, 9, 1752474268973154392⟩,
  ⟨61, 50, 9, 193080340280382629⟩,
  ⟨73, 27, 9, 4870491368889959854168⟩,
  ⟨73, 46, 9, 5018602448409779529758⟩,
  ⟨97, 22, 9, 25099004005659299691764211713⟩,
  ⟨97, 75, 9, 20440678486120149003908060548⟩,
  ⟨109, 33, 8, 49557337521901917381752095116168⟩,
  ⟨109, 76, 8, 174959542040213265832536644378660⟩,
  ⟨157, 28, 8, 58829742289168403729764340211618335530388853776⟩,
  ⟨157, 129, 8, 145592253497575138398861965976457089051588577380⟩,
  ⟨181, 19, 8, 1532607465554217686073203018310197479170397791448989827⟩,
  ⟨181, 162, 8, 110879936862629263717183030121928103345502406481183936⟩,
  ⟨193, 81, 8, 418996478049347796411907387220043108370208443974161728576⟩,
  ⟨193, 112, 8, 638498871393092776601832494085686576617623554818363854884⟩,
  ⟨229, 107, 7, 262941935662416055648801742954834682782612587960782126256343824211044⟩]

def l18_9 : List (Nat × Nat) := []

theorem a18_9 : (g18_9).all (G33.approved 18 9 11) = true := by decide +kernel

theorem s18_9_0 : G33.spanB (G33.checked g18_9 l18_9) 0 128 = true := by decide +kernel

theorem s18_9_128 : G33.spanB (G33.checked g18_9 l18_9) 128 128 = true := by decide +kernel

theorem s18_9_256 : G33.spanB (G33.checked g18_9 l18_9) 256 128 = true := by decide +kernel

theorem s18_9_384 : G33.spanB (G33.checked g18_9 l18_9) 384 128 = true := by decide +kernel

theorem s18_9_512 : G33.spanB (G33.checked g18_9 l18_9) 512 128 = true := by decide +kernel

theorem s18_9_640 : G33.spanB (G33.checked g18_9 l18_9) 640 128 = true := by decide +kernel

theorem s18_9_768 : G33.spanB (G33.checked g18_9 l18_9) 768 128 = true := by decide +kernel

theorem s18_9_896 : G33.spanB (G33.checked g18_9 l18_9) 896 128 = true := by decide +kernel

theorem s18_9_1024 : G33.spanB (G33.checked g18_9 l18_9) 1024 128 = true := by decide +kernel

theorem s18_9_1152 : G33.spanB (G33.checked g18_9 l18_9) 1152 128 = true := by decide +kernel

theorem s18_9_1280 : G33.spanB (G33.checked g18_9 l18_9) 1280 128 = true := by decide +kernel

theorem s18_9_1408 : G33.spanB (G33.checked g18_9 l18_9) 1408 128 = true := by decide +kernel

theorem s18_9_1536 : G33.spanB (G33.checked g18_9 l18_9) 1536 128 = true := by decide +kernel

theorem e18_9 : ∀ j, j < 1664 → G33.checked g18_9 l18_9 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s18_9_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s18_9_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s18_9_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s18_9_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s18_9_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s18_9_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s18_9_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s18_9_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s18_9_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s18_9_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s18_9_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s18_9_1408 (by omega) (by omega)
  exact G33.readSpan s18_9_1536 (by omega) (by omega)

theorem shut18_9 : G33.Shut 11 (18, 9) :=
  G33.finish (G33.packCert g18_9 a18_9 e18_9) (by
    intro t ht
    simp [l18_9] at ht)

def g18_10 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 6648789004⟩,
  ⟨37, 31, 10, 77319957208⟩,
  ⟨61, 11, 9, 72058043671751936⟩,
  ⟨61, 50, 9, 432490754021135874⟩,
  ⟨73, 27, 9, 1721965954347017982722⟩,
  ⟨73, 46, 9, 526495861070182812448⟩,
  ⟨97, 22, 9, 105393097838348297599987620200⟩,
  ⟨97, 75, 9, 79385334689752081963403720601⟩,
  ⟨109, 33, 8, 409055011240080379586510135369760⟩,
  ⟨109, 76, 8, 1836796260603988185217880916624⟩,
  ⟨157, 28, 8, 137440301310598031240919040705824330992325231061⟩,
  ⟨157, 129, 8, 91411108505647680689564044722291894762435856014⟩,
  ⟨181, 19, 8, 1595386196118606507400497930032303108720876493180407137⟩,
  ⟨181, 162, 8, 383529453437636107331999876918521381668900747275142192⟩,
  ⟨193, 81, 8, 804946750368579222070544099566061379721744791463375799298⟩,
  ⟨193, 112, 8, 1595375759586535173803913716530733326916549334536721432773⟩,
  ⟨229, 107, 7, 45201319836173112902031683798592461336636477107219311834789028399171⟩,
  ⟨229, 122, 7, 115752833568977362524167892084322271409758037190745691379882118494349⟩,
  ⟨241, 64, 7, 1992955931611932440074903755818913736515601725772591978439123569241191568⟩,
  ⟨241, 177, 7, 1352862166544866925585950874449447307713452884626554524069426122791983419⟩,
  ⟨277, 60, 7, 248447005787201882252730497043316076275050790068083991995738349768463333462210947⟩]

def l18_10 : List (Nat × Nat) := []

theorem a18_10 : (g18_10).all (G33.approved 18 10 11) = true := by decide +kernel

theorem s18_10_0 : G33.spanB (G33.checked g18_10 l18_10) 0 128 = true := by decide +kernel

theorem s18_10_128 : G33.spanB (G33.checked g18_10 l18_10) 128 128 = true := by decide +kernel

theorem s18_10_256 : G33.spanB (G33.checked g18_10 l18_10) 256 128 = true := by decide +kernel

theorem s18_10_384 : G33.spanB (G33.checked g18_10 l18_10) 384 128 = true := by decide +kernel

theorem s18_10_512 : G33.spanB (G33.checked g18_10 l18_10) 512 128 = true := by decide +kernel

theorem s18_10_640 : G33.spanB (G33.checked g18_10 l18_10) 640 128 = true := by decide +kernel

theorem s18_10_768 : G33.spanB (G33.checked g18_10 l18_10) 768 128 = true := by decide +kernel

theorem s18_10_896 : G33.spanB (G33.checked g18_10 l18_10) 896 128 = true := by decide +kernel

theorem s18_10_1024 : G33.spanB (G33.checked g18_10 l18_10) 1024 128 = true := by decide +kernel

theorem s18_10_1152 : G33.spanB (G33.checked g18_10 l18_10) 1152 128 = true := by decide +kernel

theorem s18_10_1280 : G33.spanB (G33.checked g18_10 l18_10) 1280 128 = true := by decide +kernel

theorem s18_10_1408 : G33.spanB (G33.checked g18_10 l18_10) 1408 128 = true := by decide +kernel

theorem s18_10_1536 : G33.spanB (G33.checked g18_10 l18_10) 1536 128 = true := by decide +kernel

theorem e18_10 : ∀ j, j < 1664 → G33.checked g18_10 l18_10 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s18_10_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s18_10_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s18_10_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s18_10_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s18_10_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s18_10_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s18_10_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s18_10_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s18_10_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s18_10_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s18_10_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s18_10_1408 (by omega) (by omega)
  exact G33.readSpan s18_10_1536 (by omega) (by omega)

theorem shut18_10 : G33.Shut 11 (18, 10) :=
  G33.finish (G33.packCert g18_10 a18_10 e18_10) (by
    intro t ht
    simp [l18_10] at ht)

end QEG
