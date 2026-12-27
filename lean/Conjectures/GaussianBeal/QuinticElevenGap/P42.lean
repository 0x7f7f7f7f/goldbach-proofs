import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 28+18i, 28+19i, 28+20i, 28+21i, 28+22i, 28+23i, 28+24i, 29+0i, 29+1i, 29+2i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g28_18 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 46006609920⟩,
  ⟨37, 31, 10, 64961474661⟩,
  ⟨61, 11, 9, 1603271122103063098⟩,
  ⟨61, 50, 9, 227401621985423408⟩,
  ⟨73, 27, 9, 4209976859513008951333⟩,
  ⟨73, 46, 9, 907479021627943821580⟩,
  ⟨97, 22, 9, 91803207086048836858889118804⟩,
  ⟨97, 75, 9, 9904172331765665814202315313⟩,
  ⟨109, 33, 8, 310666085778756597465528624240059⟩,
  ⟨109, 76, 8, 20369549345152198503539020936458⟩,
  ⟨157, 28, 8, 114453014573225049127687875119285278766817944360⟩,
  ⟨157, 129, 8, 17171760983789924414197347742219294884913602590⟩,
  ⟨181, 19, 8, 1532607465554217686073203018310197479170397791448989827⟩,
  ⟨181, 162, 8, 1694272864339598908521883454053228298020294385798238529⟩,
  ⟨193, 81, 8, 276358340285212857102175375908041801963690698348133744906⟩,
  ⟨193, 112, 8, 501893122701326454585189632716867539750576317621450633554⟩,
  ⟨229, 107, 7, 577322986899561593823012123883422733627530419738699421594586660276635⟩,
  ⟨229, 122, 7, 195905572195312570371877431058919314270488185872476286374884649650304⟩]

def l28_18 : List (Nat × Nat) := []

theorem a28_18 : (g28_18).all (G33.approved 28 18 11) = true := by decide +kernel

theorem s28_18_0 : G33.spanB (G33.checked g28_18 l28_18) 0 128 = true := by decide +kernel

theorem s28_18_128 : G33.spanB (G33.checked g28_18 l28_18) 128 128 = true := by decide +kernel

theorem s28_18_256 : G33.spanB (G33.checked g28_18 l28_18) 256 128 = true := by decide +kernel

theorem s28_18_384 : G33.spanB (G33.checked g28_18 l28_18) 384 128 = true := by decide +kernel

theorem s28_18_512 : G33.spanB (G33.checked g28_18 l28_18) 512 128 = true := by decide +kernel

theorem s28_18_640 : G33.spanB (G33.checked g28_18 l28_18) 640 128 = true := by decide +kernel

theorem s28_18_768 : G33.spanB (G33.checked g28_18 l28_18) 768 128 = true := by decide +kernel

theorem s28_18_896 : G33.spanB (G33.checked g28_18 l28_18) 896 128 = true := by decide +kernel

theorem s28_18_1024 : G33.spanB (G33.checked g28_18 l28_18) 1024 128 = true := by decide +kernel

theorem s28_18_1152 : G33.spanB (G33.checked g28_18 l28_18) 1152 128 = true := by decide +kernel

theorem s28_18_1280 : G33.spanB (G33.checked g28_18 l28_18) 1280 128 = true := by decide +kernel

theorem s28_18_1408 : G33.spanB (G33.checked g28_18 l28_18) 1408 128 = true := by decide +kernel

theorem s28_18_1536 : G33.spanB (G33.checked g28_18 l28_18) 1536 128 = true := by decide +kernel

theorem e28_18 : ∀ j, j < 1664 → G33.checked g28_18 l28_18 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s28_18_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s28_18_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s28_18_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s28_18_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s28_18_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s28_18_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s28_18_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s28_18_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s28_18_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s28_18_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s28_18_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s28_18_1408 (by omega) (by omega)
  exact G33.readSpan s28_18_1536 (by omega) (by omega)

theorem shut28_18 : G33.Shut 11 (28, 18) :=
  G33.finish (G33.packCert g28_18 a28_18 e28_18) (by
    intro t ht
    simp [l28_18] at ht)

def g28_19 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 64961474661⟩,
  ⟨37, 31, 10, 46006609920⟩,
  ⟨61, 11, 9, 604617091728933952⟩,
  ⟨61, 50, 9, 324260702448782214⟩,
  ⟨73, 27, 9, 2728316738730371187913⟩,
  ⟨73, 46, 9, 7683623140011668966528⟩,
  ⟨97, 22, 9, 24784922938697845911251543170⟩,
  ⟨97, 75, 9, 261142373214653776867551298⟩,
  ⟨109, 33, 8, 496981439532638650077817075168259⟩,
  ⟨109, 76, 8, 25569310481363634206547344628769⟩,
  ⟨157, 28, 8, 149666142023599952980044794337085626587173390532⟩,
  ⟨157, 129, 8, 86672544322805049545506290753727260758884246066⟩,
  ⟨181, 19, 8, 1595386196118606507400497930032303108720876493180407137⟩,
  ⟨181, 162, 8, 981855367294587464806774143557531510494671926783139855⟩,
  ⟨193, 81, 8, 2241095542755659582065314616306997790063776593246754184259⟩,
  ⟨193, 112, 8, 1209272911564747753401781541896854638298145213629405167761⟩,
  ⟨229, 107, 7, 704901879667620483836445783156512780212628837697533957370548983146775⟩,
  ⟨229, 122, 7, 13593937798785677321910163405084985311529567542039408715429306503462⟩,
  ⟨241, 64, 7, 57074549902985402486716479494545758791635513005984457233912571875296164⟩,
  ⟨241, 177, 7, 2419903297784990632869860648986318491445523926442199383433891622019799049⟩]

def l28_19 : List (Nat × Nat) := []

theorem a28_19 : (g28_19).all (G33.approved 28 19 11) = true := by decide +kernel

theorem s28_19_0 : G33.spanB (G33.checked g28_19 l28_19) 0 128 = true := by decide +kernel

theorem s28_19_128 : G33.spanB (G33.checked g28_19 l28_19) 128 128 = true := by decide +kernel

theorem s28_19_256 : G33.spanB (G33.checked g28_19 l28_19) 256 128 = true := by decide +kernel

theorem s28_19_384 : G33.spanB (G33.checked g28_19 l28_19) 384 128 = true := by decide +kernel

theorem s28_19_512 : G33.spanB (G33.checked g28_19 l28_19) 512 128 = true := by decide +kernel

theorem s28_19_640 : G33.spanB (G33.checked g28_19 l28_19) 640 128 = true := by decide +kernel

theorem s28_19_768 : G33.spanB (G33.checked g28_19 l28_19) 768 128 = true := by decide +kernel

theorem s28_19_896 : G33.spanB (G33.checked g28_19 l28_19) 896 128 = true := by decide +kernel

theorem s28_19_1024 : G33.spanB (G33.checked g28_19 l28_19) 1024 128 = true := by decide +kernel

theorem s28_19_1152 : G33.spanB (G33.checked g28_19 l28_19) 1152 128 = true := by decide +kernel

theorem s28_19_1280 : G33.spanB (G33.checked g28_19 l28_19) 1280 128 = true := by decide +kernel

theorem s28_19_1408 : G33.spanB (G33.checked g28_19 l28_19) 1408 128 = true := by decide +kernel

theorem s28_19_1536 : G33.spanB (G33.checked g28_19 l28_19) 1536 128 = true := by decide +kernel

theorem e28_19 : ∀ j, j < 1664 → G33.checked g28_19 l28_19 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s28_19_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s28_19_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s28_19_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s28_19_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s28_19_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s28_19_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s28_19_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s28_19_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s28_19_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s28_19_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s28_19_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s28_19_1408 (by omega) (by omega)
  exact G33.readSpan s28_19_1536 (by omega) (by omega)

theorem shut28_19 : G33.Shut 11 (28, 19) :=
  G33.finish (G33.packCert g28_19 a28_19 e28_19) (by
    intro t ht
    simp [l28_19] at ht)

def g28_20 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 71613566275⟩,
  ⟨37, 31, 10, 16743794376⟩,
  ⟨61, 11, 9, 775161744931950820⟩,
  ⟨61, 50, 9, 1788329137264658925⟩,
  ⟨73, 27, 9, 485785401994503840768⟩,
  ⟨73, 46, 9, 5368146953049295984401⟩,
  ⟨97, 22, 9, 3880077524239547239233259908⟩,
  ⟨97, 75, 9, 74079555823254701506482709184⟩,
  ⟨109, 33, 8, 292595148110175388870228618290193⟩,
  ⟨109, 76, 8, 381367450436453319373476274618552⟩,
  ⟨157, 28, 8, 99296886301335325892503439994171339904884376228⟩,
  ⟨157, 129, 8, 29640512005498096571859009953190306038293761034⟩,
  ⟨181, 19, 8, 1532031646654902593147148521239227841220269230801921⟩,
  ⟨181, 162, 8, 1582630938729250064586407286402909128971770998454027010⟩,
  ⟨193, 81, 8, 8003252616260083938437277996488516459415358028175700754437⟩,
  ⟨193, 112, 8, 865191853125358718720332845658273369979214237774643019068⟩,
  ⟨229, 107, 7, 603665562046586865287323198538104000606351178128883772502299194168747⟩]

def l28_20 : List (Nat × Nat) := []

theorem a28_20 : (g28_20).all (G33.approved 28 20 11) = true := by decide +kernel

theorem s28_20_0 : G33.spanB (G33.checked g28_20 l28_20) 0 128 = true := by decide +kernel

theorem s28_20_128 : G33.spanB (G33.checked g28_20 l28_20) 128 128 = true := by decide +kernel

theorem s28_20_256 : G33.spanB (G33.checked g28_20 l28_20) 256 128 = true := by decide +kernel

theorem s28_20_384 : G33.spanB (G33.checked g28_20 l28_20) 384 128 = true := by decide +kernel

theorem s28_20_512 : G33.spanB (G33.checked g28_20 l28_20) 512 128 = true := by decide +kernel

theorem s28_20_640 : G33.spanB (G33.checked g28_20 l28_20) 640 128 = true := by decide +kernel

theorem s28_20_768 : G33.spanB (G33.checked g28_20 l28_20) 768 128 = true := by decide +kernel

theorem s28_20_896 : G33.spanB (G33.checked g28_20 l28_20) 896 128 = true := by decide +kernel

theorem s28_20_1024 : G33.spanB (G33.checked g28_20 l28_20) 1024 128 = true := by decide +kernel

theorem s28_20_1152 : G33.spanB (G33.checked g28_20 l28_20) 1152 128 = true := by decide +kernel

theorem s28_20_1280 : G33.spanB (G33.checked g28_20 l28_20) 1280 128 = true := by decide +kernel

theorem s28_20_1408 : G33.spanB (G33.checked g28_20 l28_20) 1408 128 = true := by decide +kernel

theorem s28_20_1536 : G33.spanB (G33.checked g28_20 l28_20) 1536 128 = true := by decide +kernel

theorem e28_20 : ∀ j, j < 1664 → G33.checked g28_20 l28_20 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s28_20_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s28_20_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s28_20_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s28_20_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s28_20_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s28_20_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s28_20_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s28_20_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s28_20_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s28_20_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s28_20_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s28_20_1408 (by omega) (by omega)
  exact G33.readSpan s28_20_1536 (by omega) (by omega)

theorem shut28_20 : G33.Shut 11 (28, 20) :=
  G33.finish (G33.packCert g28_20 a28_20 e28_20) (by
    intro t ht
    simp [l28_20] at ht)

def g28_21 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 40863007037⟩,
  ⟨37, 31, 10, 52078859674⟩,
  ⟨61, 11, 9, 480923568349519750⟩,
  ⟨61, 50, 9, 193080340280382629⟩,
  ⟨73, 27, 9, 2595568738776138860936⟩,
  ⟨73, 46, 9, 3394617775697303962242⟩,
  ⟨97, 22, 9, 11663419868496300269275219434⟩,
  ⟨97, 75, 9, 133853029458955238932417910925⟩,
  ⟨109, 33, 8, 103005873014161969412406165913864⟩,
  ⟨109, 76, 8, 16642257227175271927845246105698⟩,
  ⟨157, 28, 8, 166534147867778590734620356844345576682043343648⟩,
  ⟨157, 129, 8, 50048737388294817614183442593198515292271065878⟩,
  ⟨181, 19, 8, 315240062879009645791644426631454663392789808873154060⟩,
  ⟨181, 162, 8, 290343030041830032984423472806100675930592654721163272⟩,
  ⟨193, 81, 8, 5308661196942310149702319988624384299591587488759710223011⟩,
  ⟨193, 112, 8, 2767210364333881292417140506874658624354834343935264961889⟩,
  ⟨229, 107, 7, 89428563998374195429185030529978068816601830263243925302772766953799⟩]

def l28_21 : List (Nat × Nat) := []

theorem a28_21 : (g28_21).all (G33.approved 28 21 11) = true := by decide +kernel

theorem s28_21_0 : G33.spanB (G33.checked g28_21 l28_21) 0 128 = true := by decide +kernel

theorem s28_21_128 : G33.spanB (G33.checked g28_21 l28_21) 128 128 = true := by decide +kernel

theorem s28_21_256 : G33.spanB (G33.checked g28_21 l28_21) 256 128 = true := by decide +kernel

theorem s28_21_384 : G33.spanB (G33.checked g28_21 l28_21) 384 128 = true := by decide +kernel

theorem s28_21_512 : G33.spanB (G33.checked g28_21 l28_21) 512 128 = true := by decide +kernel

theorem s28_21_640 : G33.spanB (G33.checked g28_21 l28_21) 640 128 = true := by decide +kernel

theorem s28_21_768 : G33.spanB (G33.checked g28_21 l28_21) 768 128 = true := by decide +kernel

theorem s28_21_896 : G33.spanB (G33.checked g28_21 l28_21) 896 128 = true := by decide +kernel

theorem s28_21_1024 : G33.spanB (G33.checked g28_21 l28_21) 1024 128 = true := by decide +kernel

theorem s28_21_1152 : G33.spanB (G33.checked g28_21 l28_21) 1152 128 = true := by decide +kernel

theorem s28_21_1280 : G33.spanB (G33.checked g28_21 l28_21) 1280 128 = true := by decide +kernel

theorem s28_21_1408 : G33.spanB (G33.checked g28_21 l28_21) 1408 128 = true := by decide +kernel

theorem s28_21_1536 : G33.spanB (G33.checked g28_21 l28_21) 1536 128 = true := by decide +kernel

theorem e28_21 : ∀ j, j < 1664 → G33.checked g28_21 l28_21 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s28_21_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s28_21_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s28_21_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s28_21_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s28_21_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s28_21_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s28_21_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s28_21_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s28_21_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s28_21_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s28_21_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s28_21_1408 (by omega) (by omega)
  exact G33.readSpan s28_21_1536 (by omega) (by omega)

theorem shut28_21 : G33.Shut 11 (28, 21) :=
  G33.finish (G33.packCert g28_21 a28_21 e28_21) (by
    intro t ht
    simp [l28_21] at ht)

def g28_22 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 86711124⟩,
  ⟨37, 31, 10, 13043770690⟩,
  ⟨61, 11, 9, 1492383756749522590⟩,
  ⟨61, 50, 9, 432490754021135874⟩,
  ⟨73, 27, 9, 6450925638230548794⟩,
  ⟨73, 46, 9, 4429236336294633690828⟩,
  ⟨97, 22, 9, 1407690537185491805625159889⟩,
  ⟨97, 75, 9, 5539471731418081267142199360⟩,
  ⟨109, 33, 8, 250539849349475083259616227119616⟩,
  ⟨109, 76, 8, 609428635648191612111003468475776⟩,
  ⟨157, 28, 8, 62085677646881079212706577339780810323523809799⟩,
  ⟨157, 129, 8, 53174822995961765272507214806307966231324477858⟩,
  ⟨181, 19, 8, 1544667226939457698503195839408395316871161199612133602⟩,
  ⟨181, 162, 8, 74961025027966765446975289184066486488545996538545440⟩,
  ⟨193, 81, 8, 768272828934573505858145617370652124589276702792607190566⟩,
  ⟨193, 112, 8, 804219229072876273015455079499316728705421172555976819008⟩,
  ⟨229, 107, 7, 460755409478612523862005381462972738795355775919777998678228289847300⟩,
  ⟨229, 122, 7, 580152412203516146423559148975893611161628123046948198534118085232222⟩,
  ⟨241, 64, 7, 717799101087185581841022593713005189269607536663056599414562549212910368⟩,
  ⟨241, 177, 7, 353742332789094415034356411717290485825508032610365599779096957435602352⟩,
  ⟨277, 60, 7, 174577469629857891292863333829439797482125939573472304100400401190684973110790459489⟩]

def l28_22 : List (Nat × Nat) := []

theorem a28_22 : (g28_22).all (G33.approved 28 22 11) = true := by decide +kernel

theorem s28_22_0 : G33.spanB (G33.checked g28_22 l28_22) 0 128 = true := by decide +kernel

theorem s28_22_128 : G33.spanB (G33.checked g28_22 l28_22) 128 128 = true := by decide +kernel

theorem s28_22_256 : G33.spanB (G33.checked g28_22 l28_22) 256 128 = true := by decide +kernel

theorem s28_22_384 : G33.spanB (G33.checked g28_22 l28_22) 384 128 = true := by decide +kernel

theorem s28_22_512 : G33.spanB (G33.checked g28_22 l28_22) 512 128 = true := by decide +kernel

theorem s28_22_640 : G33.spanB (G33.checked g28_22 l28_22) 640 128 = true := by decide +kernel

theorem s28_22_768 : G33.spanB (G33.checked g28_22 l28_22) 768 128 = true := by decide +kernel

theorem s28_22_896 : G33.spanB (G33.checked g28_22 l28_22) 896 128 = true := by decide +kernel

theorem s28_22_1024 : G33.spanB (G33.checked g28_22 l28_22) 1024 128 = true := by decide +kernel

theorem s28_22_1152 : G33.spanB (G33.checked g28_22 l28_22) 1152 128 = true := by decide +kernel

theorem s28_22_1280 : G33.spanB (G33.checked g28_22 l28_22) 1280 128 = true := by decide +kernel

theorem s28_22_1408 : G33.spanB (G33.checked g28_22 l28_22) 1408 128 = true := by decide +kernel

theorem s28_22_1536 : G33.spanB (G33.checked g28_22 l28_22) 1536 128 = true := by decide +kernel

theorem e28_22 : ∀ j, j < 1664 → G33.checked g28_22 l28_22 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s28_22_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s28_22_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s28_22_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s28_22_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s28_22_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s28_22_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s28_22_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s28_22_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s28_22_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s28_22_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s28_22_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s28_22_1408 (by omega) (by omega)
  exact G33.readSpan s28_22_1536 (by omega) (by omega)

theorem shut28_22 : G33.Shut 11 (28, 22) :=
  G33.finish (G33.packCert g28_22 a28_22 e28_22) (by
    intro t ht
    simp [l28_22] at ht)

def g28_23 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 20804803056⟩,
  ⟨37, 31, 10, 9848526983⟩,
  ⟨61, 11, 9, 541141263267657367⟩,
  ⟨61, 50, 9, 373253923845827346⟩,
  ⟨73, 27, 9, 4792717408779564237459⟩,
  ⟨73, 46, 9, 5522498513125297529319⟩,
  ⟨97, 22, 9, 43511998684271588259557345938⟩,
  ⟨97, 75, 9, 114356197494416779239247005882⟩,
  ⟨109, 33, 8, 83051777655338168035330327123236⟩,
  ⟨109, 76, 8, 474933490997117932069542332539581⟩,
  ⟨157, 28, 8, 11646630217080461157990919617943658361929604244⟩,
  ⟨157, 129, 8, 6781169354137801424045944001585147013586580782⟩,
  ⟨181, 19, 8, 431507125514672134076520193170112223949184272864396598⟩,
  ⟨181, 162, 8, 107774007800580267613541503106605767355973159321075938⟩,
  ⟨193, 81, 8, 279012972286883631094957169053542765567984353284623704645⟩,
  ⟨193, 112, 8, 1582720688515721643227504134438648562457355714555187072014⟩,
  ⟨229, 107, 7, 121320190730632736800787421753180535741063649820924858348136094499073⟩,
  ⟨229, 122, 7, 233296345443554189543127084351977083425603678356932899235896228152261⟩,
  ⟨241, 64, 7, 2212938139786882492502425837179676990823212416556892702331659887108916312⟩]

def l28_23 : List (Nat × Nat) := []

theorem a28_23 : (g28_23).all (G33.approved 28 23 11) = true := by decide +kernel

theorem s28_23_0 : G33.spanB (G33.checked g28_23 l28_23) 0 128 = true := by decide +kernel

theorem s28_23_128 : G33.spanB (G33.checked g28_23 l28_23) 128 128 = true := by decide +kernel

theorem s28_23_256 : G33.spanB (G33.checked g28_23 l28_23) 256 128 = true := by decide +kernel

theorem s28_23_384 : G33.spanB (G33.checked g28_23 l28_23) 384 128 = true := by decide +kernel

theorem s28_23_512 : G33.spanB (G33.checked g28_23 l28_23) 512 128 = true := by decide +kernel

theorem s28_23_640 : G33.spanB (G33.checked g28_23 l28_23) 640 128 = true := by decide +kernel

theorem s28_23_768 : G33.spanB (G33.checked g28_23 l28_23) 768 128 = true := by decide +kernel

theorem s28_23_896 : G33.spanB (G33.checked g28_23 l28_23) 896 128 = true := by decide +kernel

theorem s28_23_1024 : G33.spanB (G33.checked g28_23 l28_23) 1024 128 = true := by decide +kernel

theorem s28_23_1152 : G33.spanB (G33.checked g28_23 l28_23) 1152 128 = true := by decide +kernel

theorem s28_23_1280 : G33.spanB (G33.checked g28_23 l28_23) 1280 128 = true := by decide +kernel

theorem s28_23_1408 : G33.spanB (G33.checked g28_23 l28_23) 1408 128 = true := by decide +kernel

theorem s28_23_1536 : G33.spanB (G33.checked g28_23 l28_23) 1536 128 = true := by decide +kernel

theorem e28_23 : ∀ j, j < 1664 → G33.checked g28_23 l28_23 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s28_23_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s28_23_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s28_23_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s28_23_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s28_23_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s28_23_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s28_23_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s28_23_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s28_23_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s28_23_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s28_23_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s28_23_1408 (by omega) (by omega)
  exact G33.readSpan s28_23_1536 (by omega) (by omega)

theorem shut28_23 : G33.Shut 11 (28, 23) :=
  G33.finish (G33.packCert g28_23 a28_23 e28_23) (by
    intro t ht
    simp [l28_23] at ht)

def g28_24 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 96276644108⟩,
  ⟨37, 31, 10, 77319957208⟩,
  ⟨61, 11, 9, 217268926794037552⟩,
  ⟨61, 50, 9, 892847448017338947⟩,
  ⟨73, 27, 9, 537558683001046698596⟩,
  ⟨73, 46, 9, 4836514934569817429824⟩,
  ⟨97, 22, 9, 54481471383953123584844139558⟩,
  ⟨97, 75, 9, 104639783245430526952011351274⟩,
  ⟨109, 33, 8, 289392024436859661586592447023136⟩,
  ⟨109, 76, 8, 325431805614663872524353641168967⟩,
  ⟨157, 28, 8, 74261572717700865581061119375073322030776751168⟩,
  ⟨157, 129, 8, 137440301310598031240919040705824330992325231061⟩,
  ⟨181, 19, 8, 769251888576280607373766043299348430727568924023636001⟩,
  ⟨181, 162, 8, 781342274426544093282793141839711239375363514800671810⟩,
  ⟨193, 81, 8, 1572411075061236609929733384720221613354752440818861654627⟩,
  ⟨193, 112, 8, 7478581233631370002326867529672628725363839248319834792077⟩,
  ⟨229, 107, 7, 462065966806327740853587097192573058232719082884900669793162653446464⟩]

def l28_24 : List (Nat × Nat) := []

theorem a28_24 : (g28_24).all (G33.approved 28 24 11) = true := by decide +kernel

theorem s28_24_0 : G33.spanB (G33.checked g28_24 l28_24) 0 128 = true := by decide +kernel

theorem s28_24_128 : G33.spanB (G33.checked g28_24 l28_24) 128 128 = true := by decide +kernel

theorem s28_24_256 : G33.spanB (G33.checked g28_24 l28_24) 256 128 = true := by decide +kernel

theorem s28_24_384 : G33.spanB (G33.checked g28_24 l28_24) 384 128 = true := by decide +kernel

theorem s28_24_512 : G33.spanB (G33.checked g28_24 l28_24) 512 128 = true := by decide +kernel

theorem s28_24_640 : G33.spanB (G33.checked g28_24 l28_24) 640 128 = true := by decide +kernel

theorem s28_24_768 : G33.spanB (G33.checked g28_24 l28_24) 768 128 = true := by decide +kernel

theorem s28_24_896 : G33.spanB (G33.checked g28_24 l28_24) 896 128 = true := by decide +kernel

theorem s28_24_1024 : G33.spanB (G33.checked g28_24 l28_24) 1024 128 = true := by decide +kernel

theorem s28_24_1152 : G33.spanB (G33.checked g28_24 l28_24) 1152 128 = true := by decide +kernel

theorem s28_24_1280 : G33.spanB (G33.checked g28_24 l28_24) 1280 128 = true := by decide +kernel

theorem s28_24_1408 : G33.spanB (G33.checked g28_24 l28_24) 1408 128 = true := by decide +kernel

theorem s28_24_1536 : G33.spanB (G33.checked g28_24 l28_24) 1536 128 = true := by decide +kernel

theorem e28_24 : ∀ j, j < 1664 → G33.checked g28_24 l28_24 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s28_24_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s28_24_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s28_24_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s28_24_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s28_24_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s28_24_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s28_24_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s28_24_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s28_24_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s28_24_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s28_24_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s28_24_1408 (by omega) (by omega)
  exact G33.readSpan s28_24_1536 (by omega) (by omega)

theorem shut28_24 : G33.Shut 11 (28, 24) :=
  G33.finish (G33.packCert g28_24 a28_24 e28_24) (by
    intro t ht
    simp [l28_24] at ht)

def g29_0 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 10742514593⟩,
  ⟨37, 31, 10, 10742514593⟩,
  ⟨61, 11, 9, 1935033886583836892⟩,
  ⟨61, 50, 9, 1935033886583836892⟩,
  ⟨73, 27, 9, 3551635395061923993860⟩,
  ⟨73, 46, 9, 3551635395061923993860⟩,
  ⟨97, 22, 9, 5539471731418081267142199360⟩,
  ⟨97, 75, 9, 5539471731418081267142199360⟩,
  ⟨109, 33, 8, 630657412181985197278546755240300⟩,
  ⟨109, 76, 8, 630657412181985197278546755240300⟩,
  ⟨157, 28, 8, 85664187336782294103337352207290614644667453515⟩,
  ⟨157, 129, 8, 85664187336782294103337352207290614644667453515⟩,
  ⟨181, 19, 8, 981855367294587464806774143557531510494671926783139855⟩,
  ⟨181, 162, 8, 981855367294587464806774143557531510494671926783139855⟩,
  ⟨193, 81, 8, 3940070286545516874588271057858201045778519806259726059573⟩,
  ⟨193, 112, 8, 3940070286545516874588271057858201045778519806259726059573⟩,
  ⟨229, 107, 7, 10571605322312091032602418555300013989856626955423023646988934590632⟩,
  ⟨229, 122, 7, 10571605322312091032602418555300013989856626955423023646988934590632⟩,
  ⟨241, 64, 7, 1035288978198517530689341837135452915945249847199627480277281133039716932⟩,
  ⟨241, 177, 7, 1035288978198517530689341837135452915945249847199627480277281133039716932⟩,
  ⟨277, 60, 7, 1132003162133788449772960120392702211349612818926155893617385074618990750010326016⟩]

def l29_0 : List (Nat × Nat) := []

theorem a29_0 : (g29_0).all (G33.approved 29 0 11) = true := by decide +kernel

theorem s29_0_0 : G33.spanB (G33.checked g29_0 l29_0) 0 128 = true := by decide +kernel

theorem s29_0_128 : G33.spanB (G33.checked g29_0 l29_0) 128 128 = true := by decide +kernel

theorem s29_0_256 : G33.spanB (G33.checked g29_0 l29_0) 256 128 = true := by decide +kernel

theorem s29_0_384 : G33.spanB (G33.checked g29_0 l29_0) 384 128 = true := by decide +kernel

theorem s29_0_512 : G33.spanB (G33.checked g29_0 l29_0) 512 128 = true := by decide +kernel

theorem s29_0_640 : G33.spanB (G33.checked g29_0 l29_0) 640 128 = true := by decide +kernel

theorem s29_0_768 : G33.spanB (G33.checked g29_0 l29_0) 768 128 = true := by decide +kernel

theorem s29_0_896 : G33.spanB (G33.checked g29_0 l29_0) 896 128 = true := by decide +kernel

theorem s29_0_1024 : G33.spanB (G33.checked g29_0 l29_0) 1024 128 = true := by decide +kernel

theorem s29_0_1152 : G33.spanB (G33.checked g29_0 l29_0) 1152 128 = true := by decide +kernel

theorem s29_0_1280 : G33.spanB (G33.checked g29_0 l29_0) 1280 128 = true := by decide +kernel

theorem s29_0_1408 : G33.spanB (G33.checked g29_0 l29_0) 1408 128 = true := by decide +kernel

theorem s29_0_1536 : G33.spanB (G33.checked g29_0 l29_0) 1536 128 = true := by decide +kernel

theorem e29_0 : ∀ j, j < 1664 → G33.checked g29_0 l29_0 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s29_0_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s29_0_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s29_0_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s29_0_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s29_0_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s29_0_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s29_0_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s29_0_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s29_0_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s29_0_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s29_0_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s29_0_1408 (by omega) (by omega)
  exact G33.readSpan s29_0_1536 (by omega) (by omega)

theorem shut29_0 : G33.Shut 11 (29, 0) :=
  G33.finish (G33.packCert g29_0 a29_0 e29_0) (by
    intro t ht
    simp [l29_0] at ht)

def g29_1 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 17822688022⟩,
  ⟨37, 31, 10, 1393975625⟩,
  ⟨61, 11, 9, 921013671251281606⟩,
  ⟨61, 50, 9, 1662539082713792282⟩,
  ⟨73, 27, 9, 153054368656534031105⟩,
  ⟨73, 46, 9, 376007390538536519682⟩,
  ⟨97, 22, 9, 133853029458955238932417910925⟩,
  ⟨97, 75, 9, 114356197494416779239247005882⟩,
  ⟨109, 33, 8, 1592051782192587488153697042544⟩,
  ⟨109, 76, 8, 406561044132988341075257007825429⟩,
  ⟨157, 28, 8, 91433243333327859349338779594141128568107307542⟩,
  ⟨157, 129, 8, 97231500344276907375400523525151235598838750179⟩,
  ⟨181, 19, 8, 1694272864339598908521883454053228298020294385798238529⟩,
  ⟨181, 162, 8, 1582630938729250064586407286402909128971770998454027010⟩,
  ⟨193, 81, 8, 1576172103420878848821837724725813251081237255117873371136⟩,
  ⟨193, 112, 8, 9746779490142104295258355084694100984089053304021805834266⟩,
  ⟨229, 107, 7, 331004973792696986262124951196634486463541406175172497916023150818441⟩,
  ⟨229, 122, 7, 651149748268955998839176288432577947734950835225742419127159849231266⟩]

def l29_1 : List (Nat × Nat) := []

theorem a29_1 : (g29_1).all (G33.approved 29 1 11) = true := by decide +kernel

theorem s29_1_0 : G33.spanB (G33.checked g29_1 l29_1) 0 128 = true := by decide +kernel

theorem s29_1_128 : G33.spanB (G33.checked g29_1 l29_1) 128 128 = true := by decide +kernel

theorem s29_1_256 : G33.spanB (G33.checked g29_1 l29_1) 256 128 = true := by decide +kernel

theorem s29_1_384 : G33.spanB (G33.checked g29_1 l29_1) 384 128 = true := by decide +kernel

theorem s29_1_512 : G33.spanB (G33.checked g29_1 l29_1) 512 128 = true := by decide +kernel

theorem s29_1_640 : G33.spanB (G33.checked g29_1 l29_1) 640 128 = true := by decide +kernel

theorem s29_1_768 : G33.spanB (G33.checked g29_1 l29_1) 768 128 = true := by decide +kernel

theorem s29_1_896 : G33.spanB (G33.checked g29_1 l29_1) 896 128 = true := by decide +kernel

theorem s29_1_1024 : G33.spanB (G33.checked g29_1 l29_1) 1024 128 = true := by decide +kernel

theorem s29_1_1152 : G33.spanB (G33.checked g29_1 l29_1) 1152 128 = true := by decide +kernel

theorem s29_1_1280 : G33.spanB (G33.checked g29_1 l29_1) 1280 128 = true := by decide +kernel

theorem s29_1_1408 : G33.spanB (G33.checked g29_1 l29_1) 1408 128 = true := by decide +kernel

theorem s29_1_1536 : G33.spanB (G33.checked g29_1 l29_1) 1536 128 = true := by decide +kernel

theorem e29_1 : ∀ j, j < 1664 → G33.checked g29_1 l29_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s29_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s29_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s29_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s29_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s29_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s29_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s29_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s29_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s29_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s29_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s29_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s29_1_1408 (by omega) (by omega)
  exact G33.readSpan s29_1_1536 (by omega) (by omega)

theorem shut29_1 : G33.Shut 11 (29, 1) :=
  G33.finish (G33.packCert g29_1 a29_1 e29_1) (by
    intro t ht
    simp [l29_1] at ht)

def g29_2 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 6648789004⟩,
  ⟨37, 31, 10, 36777329870⟩,
  ⟨61, 11, 9, 38299293966401668⟩,
  ⟨61, 50, 9, 38299706551699844⟩,
  ⟨73, 27, 9, 7108071833674472001593⟩,
  ⟨73, 46, 9, 643240874749110788352⟩,
  ⟨97, 22, 9, 74079555823254701506482709184⟩,
  ⟨97, 75, 9, 104639783245430526952011351274⟩,
  ⟨109, 33, 8, 332293011063157393407025756703258⟩,
  ⟨109, 76, 8, 179145523669573597535401557533704⟩,
  ⟨157, 28, 8, 3083814231669728481155921124055361615852212268⟩,
  ⟨157, 129, 8, 51447827469401498658749399391664859596070526241⟩,
  ⟨181, 19, 8, 792656869650801159014918406788535405735651126255093379⟩,
  ⟨181, 162, 8, 290343030041830032984423472806100675930592654721163272⟩,
  ⟨193, 81, 8, 8294680119785103068956489649290137098925028446906723801350⟩,
  ⟨193, 112, 8, 3630875021863926529079486768605214669053063742394415876171⟩,
  ⟨229, 107, 7, 466331159539067533399650385444155388852941954176055151704733950937936⟩,
  ⟨229, 122, 7, 378541022293695533818107345734087377090989894949973354548631238443027⟩]

def l29_2 : List (Nat × Nat) := []

theorem a29_2 : (g29_2).all (G33.approved 29 2 11) = true := by decide +kernel

theorem s29_2_0 : G33.spanB (G33.checked g29_2 l29_2) 0 128 = true := by decide +kernel

theorem s29_2_128 : G33.spanB (G33.checked g29_2 l29_2) 128 128 = true := by decide +kernel

theorem s29_2_256 : G33.spanB (G33.checked g29_2 l29_2) 256 128 = true := by decide +kernel

theorem s29_2_384 : G33.spanB (G33.checked g29_2 l29_2) 384 128 = true := by decide +kernel

theorem s29_2_512 : G33.spanB (G33.checked g29_2 l29_2) 512 128 = true := by decide +kernel

theorem s29_2_640 : G33.spanB (G33.checked g29_2 l29_2) 640 128 = true := by decide +kernel

theorem s29_2_768 : G33.spanB (G33.checked g29_2 l29_2) 768 128 = true := by decide +kernel

theorem s29_2_896 : G33.spanB (G33.checked g29_2 l29_2) 896 128 = true := by decide +kernel

theorem s29_2_1024 : G33.spanB (G33.checked g29_2 l29_2) 1024 128 = true := by decide +kernel

theorem s29_2_1152 : G33.spanB (G33.checked g29_2 l29_2) 1152 128 = true := by decide +kernel

theorem s29_2_1280 : G33.spanB (G33.checked g29_2 l29_2) 1280 128 = true := by decide +kernel

theorem s29_2_1408 : G33.spanB (G33.checked g29_2 l29_2) 1408 128 = true := by decide +kernel

theorem s29_2_1536 : G33.spanB (G33.checked g29_2 l29_2) 1536 128 = true := by decide +kernel

theorem e29_2 : ∀ j, j < 1664 → G33.checked g29_2 l29_2 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s29_2_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s29_2_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s29_2_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s29_2_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s29_2_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s29_2_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s29_2_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s29_2_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s29_2_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s29_2_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s29_2_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s29_2_1408 (by omega) (by omega)
  exact G33.readSpan s29_2_1536 (by omega) (by omega)

theorem shut29_2 : G33.Shut 11 (29, 2) :=
  G33.finish (G33.packCert g29_2 a29_2 e29_2) (by
    intro t ht
    simp [l29_2] at ht)

end QEG
