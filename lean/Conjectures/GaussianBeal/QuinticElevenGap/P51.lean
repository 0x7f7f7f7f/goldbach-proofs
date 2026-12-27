import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 32+14i, 32+15i, 32+16i, 32+17i, 32+18i, 32+19i, 33+0i, 33+1i, 33+2i, 33+3i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g32_14 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 29356015634⟩,
  ⟨37, 31, 10, 9742504996⟩,
  ⟨61, 11, 9, 2657387869636897⟩,
  ⟨61, 50, 9, 1455791217086302987⟩,
  ⟨73, 27, 9, 3394617775697303962242⟩,
  ⟨73, 46, 9, 537558683001046698596⟩,
  ⟨97, 22, 9, 43511998684271588259557345938⟩,
  ⟨97, 75, 9, 107866702104070013240786084138⟩,
  ⟨109, 33, 8, 40565666727246365061482986508436⟩,
  ⟨109, 76, 8, 297267572869758349733689570311794⟩,
  ⟨157, 28, 8, 120637292643061621030984932017296727439257152096⟩,
  ⟨157, 129, 8, 10834248528147444827066023000016749891110966493⟩,
  ⟨181, 19, 8, 1922039806349895503282060232601409460467972087683764373⟩,
  ⟨181, 162, 8, 503423014414298073017204255576087166807972859082702896⟩,
  ⟨193, 81, 8, 6798226737879856583107142665791855306391293814414346683501⟩,
  ⟨193, 112, 8, 804946750368579222070544099566061379721744791463375799298⟩]

def l32_14 : List (Nat × Nat) := []

theorem a32_14 : (g32_14).all (G33.approved 32 14 11) = true := by decide +kernel

theorem s32_14_0 : G33.spanB (G33.checked g32_14 l32_14) 0 128 = true := by decide +kernel

theorem s32_14_128 : G33.spanB (G33.checked g32_14 l32_14) 128 128 = true := by decide +kernel

theorem s32_14_256 : G33.spanB (G33.checked g32_14 l32_14) 256 128 = true := by decide +kernel

theorem s32_14_384 : G33.spanB (G33.checked g32_14 l32_14) 384 128 = true := by decide +kernel

theorem s32_14_512 : G33.spanB (G33.checked g32_14 l32_14) 512 128 = true := by decide +kernel

theorem s32_14_640 : G33.spanB (G33.checked g32_14 l32_14) 640 128 = true := by decide +kernel

theorem s32_14_768 : G33.spanB (G33.checked g32_14 l32_14) 768 128 = true := by decide +kernel

theorem s32_14_896 : G33.spanB (G33.checked g32_14 l32_14) 896 128 = true := by decide +kernel

theorem s32_14_1024 : G33.spanB (G33.checked g32_14 l32_14) 1024 128 = true := by decide +kernel

theorem s32_14_1152 : G33.spanB (G33.checked g32_14 l32_14) 1152 128 = true := by decide +kernel

theorem s32_14_1280 : G33.spanB (G33.checked g32_14 l32_14) 1280 128 = true := by decide +kernel

theorem s32_14_1408 : G33.spanB (G33.checked g32_14 l32_14) 1408 128 = true := by decide +kernel

theorem s32_14_1536 : G33.spanB (G33.checked g32_14 l32_14) 1536 128 = true := by decide +kernel

theorem e32_14 : ∀ j, j < 1664 → G33.checked g32_14 l32_14 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s32_14_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s32_14_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s32_14_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s32_14_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s32_14_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s32_14_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s32_14_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s32_14_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s32_14_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s32_14_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s32_14_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s32_14_1408 (by omega) (by omega)
  exact G33.readSpan s32_14_1536 (by omega) (by omega)

theorem shut32_14 : G33.Shut 11 (32, 14) :=
  G33.finish (G33.packCert g32_14 a32_14 e32_14) (by
    intro t ht
    simp [l32_14] at ht)

def g32_15 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 18260110379⟩,
  ⟨37, 31, 10, 40139601664⟩,
  ⟨61, 11, 9, 75278037629529392⟩,
  ⟨61, 50, 9, 951009107527985⟩,
  ⟨73, 27, 9, 5368146953049295984401⟩,
  ⟨73, 46, 9, 4792717408779564237459⟩,
  ⟨97, 22, 9, 54481471383953123584844139558⟩,
  ⟨97, 75, 9, 115219480978931831999397234234⟩,
  ⟨109, 33, 8, 164993530962488505303767445948224⟩,
  ⟨109, 76, 8, 238793683348706957236184988074759⟩,
  ⟨157, 28, 8, 39452893448190953179229805500480066347646191488⟩,
  ⟨157, 129, 8, 51522389374039025155333607042327527384168544530⟩,
  ⟨181, 19, 8, 708278892258645789961021094138207763677572660319497434⟩,
  ⟨181, 162, 8, 2698797794019514690363029343456484925206068493218089172⟩,
  ⟨193, 81, 8, 3139191445568182875794792503400358782743539342811933350283⟩,
  ⟨193, 112, 8, 418996478049347796411907387220043108370208443974161728576⟩,
  ⟨229, 107, 7, 31284744271897134952788693012340739601571025189942641288443600355403⟩]

def l32_15 : List (Nat × Nat) := []

theorem a32_15 : (g32_15).all (G33.approved 32 15 11) = true := by decide +kernel

theorem s32_15_0 : G33.spanB (G33.checked g32_15 l32_15) 0 128 = true := by decide +kernel

theorem s32_15_128 : G33.spanB (G33.checked g32_15 l32_15) 128 128 = true := by decide +kernel

theorem s32_15_256 : G33.spanB (G33.checked g32_15 l32_15) 256 128 = true := by decide +kernel

theorem s32_15_384 : G33.spanB (G33.checked g32_15 l32_15) 384 128 = true := by decide +kernel

theorem s32_15_512 : G33.spanB (G33.checked g32_15 l32_15) 512 128 = true := by decide +kernel

theorem s32_15_640 : G33.spanB (G33.checked g32_15 l32_15) 640 128 = true := by decide +kernel

theorem s32_15_768 : G33.spanB (G33.checked g32_15 l32_15) 768 128 = true := by decide +kernel

theorem s32_15_896 : G33.spanB (G33.checked g32_15 l32_15) 896 128 = true := by decide +kernel

theorem s32_15_1024 : G33.spanB (G33.checked g32_15 l32_15) 1024 128 = true := by decide +kernel

theorem s32_15_1152 : G33.spanB (G33.checked g32_15 l32_15) 1152 128 = true := by decide +kernel

theorem s32_15_1280 : G33.spanB (G33.checked g32_15 l32_15) 1280 128 = true := by decide +kernel

theorem s32_15_1408 : G33.spanB (G33.checked g32_15 l32_15) 1408 128 = true := by decide +kernel

theorem s32_15_1536 : G33.spanB (G33.checked g32_15 l32_15) 1536 128 = true := by decide +kernel

theorem e32_15 : ∀ j, j < 1664 → G33.checked g32_15 l32_15 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s32_15_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s32_15_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s32_15_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s32_15_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s32_15_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s32_15_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s32_15_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s32_15_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s32_15_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s32_15_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s32_15_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s32_15_1408 (by omega) (by omega)
  exact G33.readSpan s32_15_1536 (by omega) (by omega)

theorem shut32_15 : G33.Shut 11 (32, 15) :=
  G33.finish (G33.packCert g32_15 a32_15 e32_15) (by
    intro t ht
    simp [l32_15] at ht)

def g32_16 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 36777329870⟩,
  ⟨37, 31, 10, 99053997589⟩,
  ⟨61, 11, 9, 156662828856512512⟩,
  ⟨61, 50, 9, 1229485310019217672⟩,
  ⟨73, 27, 9, 7683623140011668966528⟩,
  ⟨73, 46, 9, 6450925638230548794⟩,
  ⟨97, 22, 9, 52634241268127122303295240880⟩,
  ⟨97, 75, 9, 2561500789462583126999014944⟩,
  ⟨109, 33, 8, 1836796260603988185217880916624⟩,
  ⟨109, 76, 8, 334680199941382779427446386383384⟩,
  ⟨157, 28, 8, 102851521791614191776200667606446033834162332944⟩,
  ⟨157, 129, 8, 45762680856417707029812792885754855800472642356⟩,
  ⟨181, 19, 8, 2318269090281113765809446067068832677035085237244662979⟩,
  ⟨181, 162, 8, 1245814340686705497697589136049515344814257569184874516⟩,
  ⟨193, 81, 8, 6494800004831506968033750453559156985278536602319003425641⟩,
  ⟨193, 112, 8, 819415953342193991267431132698788734856868609345651966529⟩,
  ⟨229, 107, 7, 1900786009329024676837785161249083544471451960201213553150319926629⟩,
  ⟨229, 122, 7, 17205476697099854417294886084265030377448574087196699254099662237986⟩]

def l32_16 : List (Nat × Nat) := []

theorem a32_16 : (g32_16).all (G33.approved 32 16 11) = true := by decide +kernel

theorem s32_16_0 : G33.spanB (G33.checked g32_16 l32_16) 0 128 = true := by decide +kernel

theorem s32_16_128 : G33.spanB (G33.checked g32_16 l32_16) 128 128 = true := by decide +kernel

theorem s32_16_256 : G33.spanB (G33.checked g32_16 l32_16) 256 128 = true := by decide +kernel

theorem s32_16_384 : G33.spanB (G33.checked g32_16 l32_16) 384 128 = true := by decide +kernel

theorem s32_16_512 : G33.spanB (G33.checked g32_16 l32_16) 512 128 = true := by decide +kernel

theorem s32_16_640 : G33.spanB (G33.checked g32_16 l32_16) 640 128 = true := by decide +kernel

theorem s32_16_768 : G33.spanB (G33.checked g32_16 l32_16) 768 128 = true := by decide +kernel

theorem s32_16_896 : G33.spanB (G33.checked g32_16 l32_16) 896 128 = true := by decide +kernel

theorem s32_16_1024 : G33.spanB (G33.checked g32_16 l32_16) 1024 128 = true := by decide +kernel

theorem s32_16_1152 : G33.spanB (G33.checked g32_16 l32_16) 1152 128 = true := by decide +kernel

theorem s32_16_1280 : G33.spanB (G33.checked g32_16 l32_16) 1280 128 = true := by decide +kernel

theorem s32_16_1408 : G33.spanB (G33.checked g32_16 l32_16) 1408 128 = true := by decide +kernel

theorem s32_16_1536 : G33.spanB (G33.checked g32_16 l32_16) 1536 128 = true := by decide +kernel

theorem e32_16 : ∀ j, j < 1664 → G33.checked g32_16 l32_16 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s32_16_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s32_16_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s32_16_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s32_16_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s32_16_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s32_16_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s32_16_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s32_16_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s32_16_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s32_16_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s32_16_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s32_16_1408 (by omega) (by omega)
  exact G33.readSpan s32_16_1536 (by omega) (by omega)

theorem shut32_16 : G33.Shut 11 (32, 16) :=
  G33.finish (G33.packCert g32_16 a32_16 e32_16) (by
    intro t ht
    simp [l32_16] at ht)

def g32_17 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 1393975625⟩,
  ⟨37, 31, 10, 6648789004⟩,
  ⟨61, 11, 9, 563468302961936⟩,
  ⟨61, 50, 9, 1337717523566825613⟩,
  ⟨73, 27, 9, 907479021627943821580⟩,
  ⟨73, 46, 9, 2595568738776138860936⟩,
  ⟨97, 22, 9, 50373750854901302928747594337⟩,
  ⟨97, 75, 9, 60780976050897307662650967095⟩,
  ⟨109, 33, 8, 174959542040213265832536644378660⟩,
  ⟨109, 76, 8, 111802857565338404018058686931137⟩,
  ⟨157, 28, 8, 17737507640275085443154918531622904214325862664⟩,
  ⟨157, 129, 8, 6739851408741242331764316286319873353404395557⟩,
  ⟨181, 19, 8, 2790025087203899434557699859245838994283148373899101427⟩,
  ⟨181, 162, 8, 193278478178331054759056252208898764949811171690587181⟩,
  ⟨193, 81, 8, 7895515830508997807818709571966378424963373891595595844416⟩,
  ⟨193, 112, 8, 1002301545606145455651693132417735695869604662917448664642⟩,
  ⟨229, 107, 7, 216963140889538742595362319382874328292536830729922900116202108195360⟩,
  ⟨229, 122, 7, 30599469811028655836307794559328263582692634557432629332577724950560⟩]

def l32_17 : List (Nat × Nat) := []

theorem a32_17 : (g32_17).all (G33.approved 32 17 11) = true := by decide +kernel

theorem s32_17_0 : G33.spanB (G33.checked g32_17 l32_17) 0 128 = true := by decide +kernel

theorem s32_17_128 : G33.spanB (G33.checked g32_17 l32_17) 128 128 = true := by decide +kernel

theorem s32_17_256 : G33.spanB (G33.checked g32_17 l32_17) 256 128 = true := by decide +kernel

theorem s32_17_384 : G33.spanB (G33.checked g32_17 l32_17) 384 128 = true := by decide +kernel

theorem s32_17_512 : G33.spanB (G33.checked g32_17 l32_17) 512 128 = true := by decide +kernel

theorem s32_17_640 : G33.spanB (G33.checked g32_17 l32_17) 640 128 = true := by decide +kernel

theorem s32_17_768 : G33.spanB (G33.checked g32_17 l32_17) 768 128 = true := by decide +kernel

theorem s32_17_896 : G33.spanB (G33.checked g32_17 l32_17) 896 128 = true := by decide +kernel

theorem s32_17_1024 : G33.spanB (G33.checked g32_17 l32_17) 1024 128 = true := by decide +kernel

theorem s32_17_1152 : G33.spanB (G33.checked g32_17 l32_17) 1152 128 = true := by decide +kernel

theorem s32_17_1280 : G33.spanB (G33.checked g32_17 l32_17) 1280 128 = true := by decide +kernel

theorem s32_17_1408 : G33.spanB (G33.checked g32_17 l32_17) 1408 128 = true := by decide +kernel

theorem s32_17_1536 : G33.spanB (G33.checked g32_17 l32_17) 1536 128 = true := by decide +kernel

theorem e32_17 : ∀ j, j < 1664 → G33.checked g32_17 l32_17 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s32_17_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s32_17_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s32_17_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s32_17_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s32_17_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s32_17_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s32_17_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s32_17_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s32_17_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s32_17_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s32_17_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s32_17_1408 (by omega) (by omega)
  exact G33.readSpan s32_17_1536 (by omega) (by omega)

theorem shut32_17 : G33.Shut 11 (32, 17) :=
  G33.finish (G33.packCert g32_17 a32_17 e32_17) (by
    intro t ht
    simp [l32_17] at ht)

def g32_18 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 10742514593⟩,
  ⟨37, 31, 10, 17822688022⟩,
  ⟨61, 11, 9, 229108037791757344⟩,
  ⟨61, 50, 9, 108475105466098852⟩,
  ⟨73, 27, 9, 1372442859284095565859⟩,
  ⟨73, 46, 9, 485785401994503840768⟩,
  ⟨97, 22, 9, 49894846123303265566216842754⟩,
  ⟨97, 75, 9, 4048090183411913345354361820⟩,
  ⟨109, 33, 8, 324803369488570788625938003758084⟩,
  ⟨109, 76, 8, 492571086474707018172565221574881⟩,
  ⟨157, 28, 8, 286969738518145824185845020107450112542842883⟩,
  ⟨157, 129, 8, 102552868538451587513692841731604528369482335267⟩,
  ⟨181, 19, 8, 1689739288775007466487891138980118830098459078352210372⟩,
  ⟨181, 162, 8, 627014211324032491538333712853604298280739326024443678⟩,
  ⟨193, 81, 8, 10038810034455471119810079875965810777545487795758385262932⟩,
  ⟨193, 112, 8, 2208493821236216854274588704261555292904927079074136657924⟩,
  ⟨229, 107, 7, 168927634908834341071323425342505266262094254577017918235436613635078⟩,
  ⟨229, 122, 7, 547842017242601622325865660540999152068922918111747105829007284144234⟩,
  ⟨241, 64, 7, 1700455768612999099558535380338627706863229751359101009535182885993085349⟩]

def l32_18 : List (Nat × Nat) := []

theorem a32_18 : (g32_18).all (G33.approved 32 18 11) = true := by decide +kernel

theorem s32_18_0 : G33.spanB (G33.checked g32_18 l32_18) 0 128 = true := by decide +kernel

theorem s32_18_128 : G33.spanB (G33.checked g32_18 l32_18) 128 128 = true := by decide +kernel

theorem s32_18_256 : G33.spanB (G33.checked g32_18 l32_18) 256 128 = true := by decide +kernel

theorem s32_18_384 : G33.spanB (G33.checked g32_18 l32_18) 384 128 = true := by decide +kernel

theorem s32_18_512 : G33.spanB (G33.checked g32_18 l32_18) 512 128 = true := by decide +kernel

theorem s32_18_640 : G33.spanB (G33.checked g32_18 l32_18) 640 128 = true := by decide +kernel

theorem s32_18_768 : G33.spanB (G33.checked g32_18 l32_18) 768 128 = true := by decide +kernel

theorem s32_18_896 : G33.spanB (G33.checked g32_18 l32_18) 896 128 = true := by decide +kernel

theorem s32_18_1024 : G33.spanB (G33.checked g32_18 l32_18) 1024 128 = true := by decide +kernel

theorem s32_18_1152 : G33.spanB (G33.checked g32_18 l32_18) 1152 128 = true := by decide +kernel

theorem s32_18_1280 : G33.spanB (G33.checked g32_18 l32_18) 1280 128 = true := by decide +kernel

theorem s32_18_1408 : G33.spanB (G33.checked g32_18 l32_18) 1408 128 = true := by decide +kernel

theorem s32_18_1536 : G33.spanB (G33.checked g32_18 l32_18) 1536 128 = true := by decide +kernel

theorem e32_18 : ∀ j, j < 1664 → G33.checked g32_18 l32_18 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s32_18_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s32_18_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s32_18_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s32_18_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s32_18_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s32_18_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s32_18_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s32_18_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s32_18_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s32_18_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s32_18_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s32_18_1408 (by omega) (by omega)
  exact G33.readSpan s32_18_1536 (by omega) (by omega)

theorem shut32_18 : G33.Shut 11 (32, 18) :=
  G33.finish (G33.packCert g32_18 a32_18 e32_18) (by
    intro t ht
    simp [l32_18] at ht)

def g32_19 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 17822688022⟩,
  ⟨37, 31, 10, 10742514593⟩,
  ⟨61, 11, 9, 82190738863137793⟩,
  ⟨61, 50, 9, 72058043671751936⟩,
  ⟨73, 27, 9, 667438373662504325570⟩,
  ⟨73, 46, 9, 2728316738730371187913⟩,
  ⟨97, 22, 9, 23329864984186832636912943184⟩,
  ⟨97, 75, 9, 81817274408584801207200017408⟩,
  ⟨109, 33, 8, 53727217064463888612655575110916⟩,
  ⟨109, 76, 8, 187874816465361356768785197302114⟩,
  ⟨157, 28, 8, 4109360979752849092444928892710450074568442017⟩,
  ⟨157, 129, 8, 117080722651824928168735947856846338473521750077⟩,
  ⟨181, 19, 8, 2683270617914571770011691911698453784635576326133189265⟩,
  ⟨181, 162, 8, 2179494439003723204194438719217159982981925425928249656⟩,
  ⟨193, 81, 8, 3200642567499071051159648242524581474345761425140964926597⟩,
  ⟨193, 112, 8, 4735803821543852518026164792083726434666470991305862972674⟩,
  ⟨229, 107, 7, 35807026099279107653658742723273617929945888987068604011846985319987⟩,
  ⟨229, 122, 7, 273635954532355648089272093681459069884666147462217535174097334735985⟩]

def l32_19 : List (Nat × Nat) := []

theorem a32_19 : (g32_19).all (G33.approved 32 19 11) = true := by decide +kernel

theorem s32_19_0 : G33.spanB (G33.checked g32_19 l32_19) 0 128 = true := by decide +kernel

theorem s32_19_128 : G33.spanB (G33.checked g32_19 l32_19) 128 128 = true := by decide +kernel

theorem s32_19_256 : G33.spanB (G33.checked g32_19 l32_19) 256 128 = true := by decide +kernel

theorem s32_19_384 : G33.spanB (G33.checked g32_19 l32_19) 384 128 = true := by decide +kernel

theorem s32_19_512 : G33.spanB (G33.checked g32_19 l32_19) 512 128 = true := by decide +kernel

theorem s32_19_640 : G33.spanB (G33.checked g32_19 l32_19) 640 128 = true := by decide +kernel

theorem s32_19_768 : G33.spanB (G33.checked g32_19 l32_19) 768 128 = true := by decide +kernel

theorem s32_19_896 : G33.spanB (G33.checked g32_19 l32_19) 896 128 = true := by decide +kernel

theorem s32_19_1024 : G33.spanB (G33.checked g32_19 l32_19) 1024 128 = true := by decide +kernel

theorem s32_19_1152 : G33.spanB (G33.checked g32_19 l32_19) 1152 128 = true := by decide +kernel

theorem s32_19_1280 : G33.spanB (G33.checked g32_19 l32_19) 1280 128 = true := by decide +kernel

theorem s32_19_1408 : G33.spanB (G33.checked g32_19 l32_19) 1408 128 = true := by decide +kernel

theorem s32_19_1536 : G33.spanB (G33.checked g32_19 l32_19) 1536 128 = true := by decide +kernel

theorem e32_19 : ∀ j, j < 1664 → G33.checked g32_19 l32_19 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s32_19_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s32_19_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s32_19_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s32_19_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s32_19_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s32_19_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s32_19_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s32_19_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s32_19_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s32_19_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s32_19_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s32_19_1408 (by omega) (by omega)
  exact G33.readSpan s32_19_1536 (by omega) (by omega)

theorem shut32_19 : G33.Shut 11 (32, 19) :=
  G33.finish (G33.packCert g32_19 a32_19 e32_19) (by
    intro t ht
    simp [l32_19] at ht)

def g33_0 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 51666259040⟩,
  ⟨37, 31, 10, 51666259040⟩,
  ⟨61, 11, 9, 883277358914093651⟩,
  ⟨61, 50, 9, 883277358914093651⟩,
  ⟨73, 27, 9, 355268182360602264800⟩,
  ⟨73, 46, 9, 355268182360602264800⟩,
  ⟨97, 22, 9, 61976545553843485344011956227⟩,
  ⟨97, 75, 9, 61976545553843485344011956227⟩,
  ⟨109, 33, 8, 578049364083911042617880516756371⟩,
  ⟨109, 76, 8, 578049364083911042617880516756371⟩,
  ⟨157, 28, 8, 108861851398643915791708850944298119122343189820⟩,
  ⟨157, 129, 8, 108861851398643915791708850944298119122343189820⟩,
  ⟨181, 19, 8, 2179494439003723204194438719217159982981925425928249656⟩,
  ⟨181, 162, 8, 2179494439003723204194438719217159982981925425928249656⟩,
  ⟨193, 81, 8, 1209272911564747753401781541896854638298145213629405167761⟩,
  ⟨193, 112, 8, 1209272911564747753401781541896854638298145213629405167761⟩,
  ⟨229, 107, 7, 173660953035342932718486548401956038110854655842880964765494331097252⟩,
  ⟨229, 122, 7, 173660953035342932718486548401956038110854655842880964765494331097252⟩,
  ⟨241, 64, 7, 2653788870477812486790160028825688080367642473508637291009050255048835595⟩]

def l33_0 : List (Nat × Nat) := []

theorem a33_0 : (g33_0).all (G33.approved 33 0 11) = true := by decide +kernel

theorem s33_0_0 : G33.spanB (G33.checked g33_0 l33_0) 0 128 = true := by decide +kernel

theorem s33_0_128 : G33.spanB (G33.checked g33_0 l33_0) 128 128 = true := by decide +kernel

theorem s33_0_256 : G33.spanB (G33.checked g33_0 l33_0) 256 128 = true := by decide +kernel

theorem s33_0_384 : G33.spanB (G33.checked g33_0 l33_0) 384 128 = true := by decide +kernel

theorem s33_0_512 : G33.spanB (G33.checked g33_0 l33_0) 512 128 = true := by decide +kernel

theorem s33_0_640 : G33.spanB (G33.checked g33_0 l33_0) 640 128 = true := by decide +kernel

theorem s33_0_768 : G33.spanB (G33.checked g33_0 l33_0) 768 128 = true := by decide +kernel

theorem s33_0_896 : G33.spanB (G33.checked g33_0 l33_0) 896 128 = true := by decide +kernel

theorem s33_0_1024 : G33.spanB (G33.checked g33_0 l33_0) 1024 128 = true := by decide +kernel

theorem s33_0_1152 : G33.spanB (G33.checked g33_0 l33_0) 1152 128 = true := by decide +kernel

theorem s33_0_1280 : G33.spanB (G33.checked g33_0 l33_0) 1280 128 = true := by decide +kernel

theorem s33_0_1408 : G33.spanB (G33.checked g33_0 l33_0) 1408 128 = true := by decide +kernel

theorem s33_0_1536 : G33.spanB (G33.checked g33_0 l33_0) 1536 128 = true := by decide +kernel

theorem e33_0 : ∀ j, j < 1664 → G33.checked g33_0 l33_0 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s33_0_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s33_0_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s33_0_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s33_0_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s33_0_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s33_0_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s33_0_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s33_0_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s33_0_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s33_0_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s33_0_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s33_0_1408 (by omega) (by omega)
  exact G33.readSpan s33_0_1536 (by omega) (by omega)

theorem shut33_0 : G33.Shut 11 (33, 0) :=
  G33.finish (G33.packCert g33_0 a33_0 e33_0) (by
    intro t ht
    simp [l33_0] at ht)

def g33_1 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 112495597832⟩,
  ⟨37, 31, 10, 43420090939⟩,
  ⟨61, 11, 9, 669198516234592352⟩,
  ⟨61, 50, 9, 298751078958105122⟩,
  ⟨73, 27, 9, 2960003311336788919024⟩,
  ⟨73, 46, 9, 8860788656999711883298⟩,
  ⟨97, 22, 9, 2359979832649184347942887687⟩,
  ⟨97, 75, 9, 154123879919147898556244495052⟩,
  ⟨109, 33, 8, 20158884132999307469591362609249⟩,
  ⟨109, 76, 8, 529894126590076699003748065411351⟩,
  ⟨157, 28, 8, 114453014573225049127687875119285278766817944360⟩,
  ⟨157, 129, 8, 171312584775723229658651963909861141244772618288⟩,
  ⟨181, 19, 8, 627014211324032491538333712853604298280739326024443678⟩,
  ⟨181, 162, 8, 1704887018450613668933624926059640057052125476261363968⟩,
  ⟨193, 81, 8, 501893122701326454585189632716867539750576317621450633554⟩,
  ⟨193, 112, 8, 865191853125358718720332845658273369979214237774643019068⟩,
  ⟨229, 107, 7, 129749697030043873392006418505513825911323235099478220105931440541706⟩,
  ⟨229, 122, 7, 457842728312238039966228726743284153506576537105707636056295519974926⟩,
  ⟨241, 64, 7, 2782404060657106416216564483561782908320378749762344423448480552675665252⟩]

def l33_1 : List (Nat × Nat) := []

theorem a33_1 : (g33_1).all (G33.approved 33 1 11) = true := by decide +kernel

theorem s33_1_0 : G33.spanB (G33.checked g33_1 l33_1) 0 128 = true := by decide +kernel

theorem s33_1_128 : G33.spanB (G33.checked g33_1 l33_1) 128 128 = true := by decide +kernel

theorem s33_1_256 : G33.spanB (G33.checked g33_1 l33_1) 256 128 = true := by decide +kernel

theorem s33_1_384 : G33.spanB (G33.checked g33_1 l33_1) 384 128 = true := by decide +kernel

theorem s33_1_512 : G33.spanB (G33.checked g33_1 l33_1) 512 128 = true := by decide +kernel

theorem s33_1_640 : G33.spanB (G33.checked g33_1 l33_1) 640 128 = true := by decide +kernel

theorem s33_1_768 : G33.spanB (G33.checked g33_1 l33_1) 768 128 = true := by decide +kernel

theorem s33_1_896 : G33.spanB (G33.checked g33_1 l33_1) 896 128 = true := by decide +kernel

theorem s33_1_1024 : G33.spanB (G33.checked g33_1 l33_1) 1024 128 = true := by decide +kernel

theorem s33_1_1152 : G33.spanB (G33.checked g33_1 l33_1) 1152 128 = true := by decide +kernel

theorem s33_1_1280 : G33.spanB (G33.checked g33_1 l33_1) 1280 128 = true := by decide +kernel

theorem s33_1_1408 : G33.spanB (G33.checked g33_1 l33_1) 1408 128 = true := by decide +kernel

theorem s33_1_1536 : G33.spanB (G33.checked g33_1 l33_1) 1536 128 = true := by decide +kernel

theorem e33_1 : ∀ j, j < 1664 → G33.checked g33_1 l33_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s33_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s33_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s33_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s33_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s33_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s33_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s33_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s33_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s33_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s33_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s33_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s33_1_1408 (by omega) (by omega)
  exact G33.readSpan s33_1_1536 (by omega) (by omega)

theorem shut33_1 : G33.Shut 11 (33, 1) :=
  G33.finish (G33.packCert g33_1 a33_1 e33_1) (by
    intro t ht
    simp [l33_1] at ht)

def g33_2 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 6189514833⟩,
  ⟨37, 31, 10, 996165284⟩,
  ⟨61, 11, 9, 12790083061022752⟩,
  ⟨61, 50, 9, 226451025463193601⟩,
  ⟨73, 27, 9, 7831382018530307214948⟩,
  ⟨73, 46, 9, 5710465953238689752233⟩,
  ⟨97, 22, 9, 15233665989302943319289233425⟩,
  ⟨97, 75, 9, 63525885665597530656773505342⟩,
  ⟨109, 33, 8, 348736702265949089667020365324992⟩,
  ⟨109, 76, 8, 373959421163346260502149380177999⟩,
  ⟨157, 28, 8, 149666142023599952980044794337085626587173390532⟩,
  ⟨157, 129, 8, 68745673869117350613478856764863451465144897037⟩,
  ⟨181, 19, 8, 193278478178331054759056252208898764949811171690587181⟩,
  ⟨181, 162, 8, 22507126359227935803102549485467240227159561698676801⟩,
  ⟨193, 81, 8, 9474251144575297587598664326130297487277766940696680614186⟩,
  ⟨193, 112, 8, 2767210364333881292417140506874658624354834343935264961889⟩,
  ⟨229, 107, 7, 658909837936283398062305801922669233942138299987431411351379699586100⟩,
  ⟨229, 122, 7, 284873931877276649769627708380546774384153809079865737666132967248388⟩]

def l33_2 : List (Nat × Nat) := []

theorem a33_2 : (g33_2).all (G33.approved 33 2 11) = true := by decide +kernel

theorem s33_2_0 : G33.spanB (G33.checked g33_2 l33_2) 0 128 = true := by decide +kernel

theorem s33_2_128 : G33.spanB (G33.checked g33_2 l33_2) 128 128 = true := by decide +kernel

theorem s33_2_256 : G33.spanB (G33.checked g33_2 l33_2) 256 128 = true := by decide +kernel

theorem s33_2_384 : G33.spanB (G33.checked g33_2 l33_2) 384 128 = true := by decide +kernel

theorem s33_2_512 : G33.spanB (G33.checked g33_2 l33_2) 512 128 = true := by decide +kernel

theorem s33_2_640 : G33.spanB (G33.checked g33_2 l33_2) 640 128 = true := by decide +kernel

theorem s33_2_768 : G33.spanB (G33.checked g33_2 l33_2) 768 128 = true := by decide +kernel

theorem s33_2_896 : G33.spanB (G33.checked g33_2 l33_2) 896 128 = true := by decide +kernel

theorem s33_2_1024 : G33.spanB (G33.checked g33_2 l33_2) 1024 128 = true := by decide +kernel

theorem s33_2_1152 : G33.spanB (G33.checked g33_2 l33_2) 1152 128 = true := by decide +kernel

theorem s33_2_1280 : G33.spanB (G33.checked g33_2 l33_2) 1280 128 = true := by decide +kernel

theorem s33_2_1408 : G33.spanB (G33.checked g33_2 l33_2) 1408 128 = true := by decide +kernel

theorem s33_2_1536 : G33.spanB (G33.checked g33_2 l33_2) 1536 128 = true := by decide +kernel

theorem e33_2 : ∀ j, j < 1664 → G33.checked g33_2 l33_2 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s33_2_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s33_2_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s33_2_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s33_2_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s33_2_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s33_2_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s33_2_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s33_2_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s33_2_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s33_2_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s33_2_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s33_2_1408 (by omega) (by omega)
  exact G33.readSpan s33_2_1536 (by omega) (by omega)

theorem shut33_2 : G33.Shut 11 (33, 2) :=
  G33.finish (G33.packCert g33_2 a33_2 e33_2) (by
    intro t ht
    simp [l33_2] at ht)

def g33_3 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 19891106433⟩,
  ⟨37, 31, 10, 38836324496⟩,
  ⟨61, 11, 9, 468520613507764870⟩,
  ⟨61, 50, 9, 1455791217086302987⟩,
  ⟨73, 27, 9, 8875507814470579791106⟩,
  ⟨73, 46, 9, 38066720688013438224⟩,
  ⟨97, 22, 9, 81817274408584801207200017408⟩,
  ⟨97, 75, 9, 79291575337552059552771213389⟩,
  ⟨109, 33, 8, 412522483768480279127951012797665⟩,
  ⟨109, 76, 8, 30518026716214544694303372058561⟩,
  ⟨157, 28, 8, 99296886301335325892503439994171339904884376228⟩,
  ⟨157, 129, 8, 94569191828787693802235651248317410727076638292⟩,
  ⟨181, 19, 8, 1245814340686705497697589136049515344814257569184874516⟩,
  ⟨181, 162, 8, 1948977116969256282463160348723271297142050534746888240⟩,
  ⟨193, 81, 8, 9962757134960067718114412333052320216940012003506800648⟩,
  ⟨193, 112, 8, 804219229072876273015455079499316728705421172555976819008⟩,
  ⟨229, 107, 7, 629415332532914402006227834504648439284262341750340936957308324241⟩]

def l33_3 : List (Nat × Nat) := []

theorem a33_3 : (g33_3).all (G33.approved 33 3 11) = true := by decide +kernel

theorem s33_3_0 : G33.spanB (G33.checked g33_3 l33_3) 0 128 = true := by decide +kernel

theorem s33_3_128 : G33.spanB (G33.checked g33_3 l33_3) 128 128 = true := by decide +kernel

theorem s33_3_256 : G33.spanB (G33.checked g33_3 l33_3) 256 128 = true := by decide +kernel

theorem s33_3_384 : G33.spanB (G33.checked g33_3 l33_3) 384 128 = true := by decide +kernel

theorem s33_3_512 : G33.spanB (G33.checked g33_3 l33_3) 512 128 = true := by decide +kernel

theorem s33_3_640 : G33.spanB (G33.checked g33_3 l33_3) 640 128 = true := by decide +kernel

theorem s33_3_768 : G33.spanB (G33.checked g33_3 l33_3) 768 128 = true := by decide +kernel

theorem s33_3_896 : G33.spanB (G33.checked g33_3 l33_3) 896 128 = true := by decide +kernel

theorem s33_3_1024 : G33.spanB (G33.checked g33_3 l33_3) 1024 128 = true := by decide +kernel

theorem s33_3_1152 : G33.spanB (G33.checked g33_3 l33_3) 1152 128 = true := by decide +kernel

theorem s33_3_1280 : G33.spanB (G33.checked g33_3 l33_3) 1280 128 = true := by decide +kernel

theorem s33_3_1408 : G33.spanB (G33.checked g33_3 l33_3) 1408 128 = true := by decide +kernel

theorem s33_3_1536 : G33.spanB (G33.checked g33_3 l33_3) 1536 128 = true := by decide +kernel

theorem e33_3 : ∀ j, j < 1664 → G33.checked g33_3 l33_3 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s33_3_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s33_3_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s33_3_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s33_3_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s33_3_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s33_3_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s33_3_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s33_3_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s33_3_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s33_3_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s33_3_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s33_3_1408 (by omega) (by omega)
  exact G33.readSpan s33_3_1536 (by omega) (by omega)

theorem shut33_3 : G33.Shut 11 (33, 3) :=
  G33.finish (G33.packCert g33_3 a33_3 e33_3) (by
    intro t ht
    simp [l33_3] at ht)

end QEG
