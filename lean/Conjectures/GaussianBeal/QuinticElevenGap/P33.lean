import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 25+7i, 25+8i, 25+9i, 25+10i, 25+11i, 25+12i, 25+13i, 25+14i, 25+15i, 25+16i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g25_7 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 71555327024⟩,
  ⟨37, 31, 10, 123621212740⟩,
  ⟨61, 11, 9, 193080340280382629⟩,
  ⟨61, 50, 9, 1000934938590421703⟩,
  ⟨73, 27, 9, 8414237359592412046628⟩,
  ⟨73, 46, 9, 3793690925656793210940⟩,
  ⟨97, 22, 9, 104639783245430526952011351274⟩,
  ⟨97, 75, 9, 139041359011524716689617854580⟩,
  ⟨109, 33, 8, 11558696226195661618262321561913⟩,
  ⟨109, 76, 8, 90325443959182476842817722278800⟩,
  ⟨157, 28, 8, 7151518743067414080748117942457207133752035137⟩,
  ⟨157, 129, 8, 23675519729265248195728420868109047428322173405⟩,
  ⟨181, 19, 8, 2299601510564849980866044387065095914383901652105921026⟩,
  ⟨181, 162, 8, 44874908871917779898845184727203950565108505428996⟩,
  ⟨193, 81, 8, 10005233026723910256037644117493686512689491044643638632865⟩,
  ⟨193, 112, 8, 4735803821543852518026164792083726434666470991305862972674⟩,
  ⟨229, 107, 7, 40523431803333461049242624077851919750590608854351814009257888073928⟩,
  ⟨229, 122, 7, 100783864943102446250606041955292497300151646119051387627672136068670⟩,
  ⟨241, 64, 7, 1773755585687800305870606283599019808814820075503651175642228277494420320⟩,
  ⟨241, 177, 7, 1352855459563270822600329232491971520897369984883842433199427801263508050⟩,
  ⟨277, 60, 7, 138625827934916843929471870302097896763711247199952248730809411049251739526854937993⟩,
  ⟨277, 217, 7, 93612326368115349881242810708716266623142901804333201647789700842344890557374019679⟩,
  ⟨313, 25, 7, 2974590561999121839128378323942501944036647290607853875189781237513962561843025186202616218609⟩]

def l25_7 : List (Nat × Nat) := []

theorem a25_7 : (g25_7).all (G33.approved 25 7 11) = true := by decide +kernel

theorem s25_7_0 : G33.spanB (G33.checked g25_7 l25_7) 0 128 = true := by decide +kernel

theorem s25_7_128 : G33.spanB (G33.checked g25_7 l25_7) 128 128 = true := by decide +kernel

theorem s25_7_256 : G33.spanB (G33.checked g25_7 l25_7) 256 128 = true := by decide +kernel

theorem s25_7_384 : G33.spanB (G33.checked g25_7 l25_7) 384 128 = true := by decide +kernel

theorem s25_7_512 : G33.spanB (G33.checked g25_7 l25_7) 512 128 = true := by decide +kernel

theorem s25_7_640 : G33.spanB (G33.checked g25_7 l25_7) 640 128 = true := by decide +kernel

theorem s25_7_768 : G33.spanB (G33.checked g25_7 l25_7) 768 128 = true := by decide +kernel

theorem s25_7_896 : G33.spanB (G33.checked g25_7 l25_7) 896 128 = true := by decide +kernel

theorem s25_7_1024 : G33.spanB (G33.checked g25_7 l25_7) 1024 128 = true := by decide +kernel

theorem s25_7_1152 : G33.spanB (G33.checked g25_7 l25_7) 1152 128 = true := by decide +kernel

theorem s25_7_1280 : G33.spanB (G33.checked g25_7 l25_7) 1280 128 = true := by decide +kernel

theorem s25_7_1408 : G33.spanB (G33.checked g25_7 l25_7) 1408 128 = true := by decide +kernel

theorem s25_7_1536 : G33.spanB (G33.checked g25_7 l25_7) 1536 128 = true := by decide +kernel

theorem e25_7 : ∀ j, j < 1664 → G33.checked g25_7 l25_7 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s25_7_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s25_7_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s25_7_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s25_7_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s25_7_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s25_7_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s25_7_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s25_7_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s25_7_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s25_7_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s25_7_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s25_7_1408 (by omega) (by omega)
  exact G33.readSpan s25_7_1536 (by omega) (by omega)

theorem shut25_7 : G33.Shut 11 (25, 7) :=
  G33.finish (G33.packCert g25_7 a25_7 e25_7) (by
    intro t ht
    simp [l25_7] at ht)

def g25_8 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 104258352273⟩,
  ⟨37, 31, 10, 19891106433⟩,
  ⟨61, 11, 9, 1788329137264658925⟩,
  ⟨61, 50, 9, 1762044358076399688⟩,
  ⟨73, 27, 9, 8047464833799917815169⟩,
  ⟨73, 46, 9, 4814652127975501103220⟩,
  ⟨97, 22, 9, 114356197494416779239247005882⟩,
  ⟨97, 75, 9, 14856575004485752871897586482⟩,
  ⟨109, 33, 8, 144536968535114454138942629995073⟩,
  ⟨109, 76, 8, 20369549345152198503539020936458⟩,
  ⟨157, 28, 8, 91369028157276952060221222706845946505831828481⟩,
  ⟨157, 129, 8, 66814778479341241717239957080096506416845696394⟩,
  ⟨181, 19, 8, 385186558245375114224795697241008497363952789169948818⟩,
  ⟨181, 162, 8, 2701033820680725213173070037645703134111514740801525332⟩,
  ⟨193, 81, 8, 705905946316164083428787575371781402005755797163927945737⟩,
  ⟨193, 112, 8, 846477127991241972492447079224448819082793573590184935924⟩,
  ⟨229, 107, 7, 270665779423560134371817539008124707291617545105488275684043621736578⟩,
  ⟨229, 122, 7, 497157127820414616854137028833673992280080929174101825646648214193382⟩]

def l25_8 : List (Nat × Nat) := []

theorem a25_8 : (g25_8).all (G33.approved 25 8 11) = true := by decide +kernel

theorem s25_8_0 : G33.spanB (G33.checked g25_8 l25_8) 0 128 = true := by decide +kernel

theorem s25_8_128 : G33.spanB (G33.checked g25_8 l25_8) 128 128 = true := by decide +kernel

theorem s25_8_256 : G33.spanB (G33.checked g25_8 l25_8) 256 128 = true := by decide +kernel

theorem s25_8_384 : G33.spanB (G33.checked g25_8 l25_8) 384 128 = true := by decide +kernel

theorem s25_8_512 : G33.spanB (G33.checked g25_8 l25_8) 512 128 = true := by decide +kernel

theorem s25_8_640 : G33.spanB (G33.checked g25_8 l25_8) 640 128 = true := by decide +kernel

theorem s25_8_768 : G33.spanB (G33.checked g25_8 l25_8) 768 128 = true := by decide +kernel

theorem s25_8_896 : G33.spanB (G33.checked g25_8 l25_8) 896 128 = true := by decide +kernel

theorem s25_8_1024 : G33.spanB (G33.checked g25_8 l25_8) 1024 128 = true := by decide +kernel

theorem s25_8_1152 : G33.spanB (G33.checked g25_8 l25_8) 1152 128 = true := by decide +kernel

theorem s25_8_1280 : G33.spanB (G33.checked g25_8 l25_8) 1280 128 = true := by decide +kernel

theorem s25_8_1408 : G33.spanB (G33.checked g25_8 l25_8) 1408 128 = true := by decide +kernel

theorem s25_8_1536 : G33.spanB (G33.checked g25_8 l25_8) 1536 128 = true := by decide +kernel

theorem e25_8 : ∀ j, j < 1664 → G33.checked g25_8 l25_8 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s25_8_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s25_8_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s25_8_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s25_8_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s25_8_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s25_8_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s25_8_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s25_8_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s25_8_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s25_8_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s25_8_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s25_8_1408 (by omega) (by omega)
  exact G33.readSpan s25_8_1536 (by omega) (by omega)

theorem shut25_8 : G33.Shut 11 (25, 8) :=
  G33.finish (G33.packCert g25_8 a25_8 e25_8) (by
    intro t ht
    simp [l25_8] at ht)

def g25_9 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 29356015634⟩,
  ⟨37, 31, 10, 6189514833⟩,
  ⟨61, 11, 9, 324260702448782214⟩,
  ⟨61, 50, 9, 217268926794037552⟩,
  ⟨73, 27, 9, 1192342709014253619257⟩,
  ⟨73, 46, 9, 657538356078578828051⟩,
  ⟨97, 22, 9, 5539471731418081267142199360⟩,
  ⟨97, 75, 9, 45058142330897661074510271752⟩,
  ⟨109, 33, 8, 165609965215303046218118834755920⟩,
  ⟨109, 76, 8, 25569310481363634206547344628769⟩,
  ⟨157, 28, 8, 23577898658192290303371751937575595535014934064⟩,
  ⟨157, 129, 8, 13592991575306041339354076717518345069799809282⟩,
  ⟨181, 19, 8, 2115926995065249098295765641697218757269489653850387000⟩,
  ⟨181, 162, 8, 438929910161461234736584722358454858744915428611461399⟩,
  ⟨193, 81, 8, 5052331525824761502431710072222470276184719866200903129172⟩,
  ⟨193, 112, 8, 2520578293332768275256483617771377409939372339336064282925⟩,
  ⟨229, 107, 7, 27829817685614744970089909318431130526695148833343054646919893033856⟩,
  ⟨229, 122, 7, 714781430150231772068106953767562170868924359283352793646909793518189⟩]

def l25_9 : List (Nat × Nat) := []

theorem a25_9 : (g25_9).all (G33.approved 25 9 11) = true := by decide +kernel

theorem s25_9_0 : G33.spanB (G33.checked g25_9 l25_9) 0 128 = true := by decide +kernel

theorem s25_9_128 : G33.spanB (G33.checked g25_9 l25_9) 128 128 = true := by decide +kernel

theorem s25_9_256 : G33.spanB (G33.checked g25_9 l25_9) 256 128 = true := by decide +kernel

theorem s25_9_384 : G33.spanB (G33.checked g25_9 l25_9) 384 128 = true := by decide +kernel

theorem s25_9_512 : G33.spanB (G33.checked g25_9 l25_9) 512 128 = true := by decide +kernel

theorem s25_9_640 : G33.spanB (G33.checked g25_9 l25_9) 640 128 = true := by decide +kernel

theorem s25_9_768 : G33.spanB (G33.checked g25_9 l25_9) 768 128 = true := by decide +kernel

theorem s25_9_896 : G33.spanB (G33.checked g25_9 l25_9) 896 128 = true := by decide +kernel

theorem s25_9_1024 : G33.spanB (G33.checked g25_9 l25_9) 1024 128 = true := by decide +kernel

theorem s25_9_1152 : G33.spanB (G33.checked g25_9 l25_9) 1152 128 = true := by decide +kernel

theorem s25_9_1280 : G33.spanB (G33.checked g25_9 l25_9) 1280 128 = true := by decide +kernel

theorem s25_9_1408 : G33.spanB (G33.checked g25_9 l25_9) 1408 128 = true := by decide +kernel

theorem s25_9_1536 : G33.spanB (G33.checked g25_9 l25_9) 1536 128 = true := by decide +kernel

theorem e25_9 : ∀ j, j < 1664 → G33.checked g25_9 l25_9 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s25_9_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s25_9_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s25_9_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s25_9_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s25_9_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s25_9_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s25_9_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s25_9_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s25_9_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s25_9_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s25_9_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s25_9_1408 (by omega) (by omega)
  exact G33.readSpan s25_9_1536 (by omega) (by omega)

theorem shut25_9 : G33.Shut 11 (25, 9) :=
  G33.finish (G33.packCert g25_9 a25_9 e25_9) (by
    intro t ht
    simp [l25_9] at ht)

def g25_10 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 18260110379⟩,
  ⟨37, 31, 10, 112495597832⟩,
  ⟨61, 11, 9, 227401621985423408⟩,
  ⟨61, 50, 9, 541141263267657367⟩,
  ⟨73, 27, 9, 4209976859513008951333⟩,
  ⟨73, 46, 9, 87929357781159085078⟩,
  ⟨97, 22, 9, 133853029458955238932417910925⟩,
  ⟨97, 75, 9, 85041967743663665161590943933⟩,
  ⟨109, 33, 8, 163247189732901579739091899412482⟩,
  ⟨109, 76, 8, 381367450436453319373476274618552⟩,
  ⟨157, 28, 8, 12335908458045321267815582980605774743510452242⟩,
  ⟨157, 129, 8, 547849892942427098039444807881941350937497603⟩,
  ⟨181, 19, 8, 145919483778019400857418615950246479238925972935656324⟩,
  ⟨181, 162, 8, 2539906121875022761228297268201511252370069927208478092⟩,
  ⟨193, 81, 8, 1681734267813186770218520544460664325822488282206545907790⟩,
  ⟨193, 112, 8, 541798284057908554117654925710669428966020250357580906599⟩,
  ⟨229, 107, 7, 94874451887534896728832078525830305603523419130845694404889598431770⟩,
  ⟨229, 122, 7, 101546095738236439636701625525489081130234700508739660543568026021908⟩,
  ⟨241, 64, 7, 1116222708641687801445200910512205724868811687555293826562418335692099938⟩,
  ⟨241, 177, 7, 442389202230508655600634048046288629395746363592416770289804168370061312⟩]

def l25_10 : List (Nat × Nat) := []

theorem a25_10 : (g25_10).all (G33.approved 25 10 11) = true := by decide +kernel

theorem s25_10_0 : G33.spanB (G33.checked g25_10 l25_10) 0 128 = true := by decide +kernel

theorem s25_10_128 : G33.spanB (G33.checked g25_10 l25_10) 128 128 = true := by decide +kernel

theorem s25_10_256 : G33.spanB (G33.checked g25_10 l25_10) 256 128 = true := by decide +kernel

theorem s25_10_384 : G33.spanB (G33.checked g25_10 l25_10) 384 128 = true := by decide +kernel

theorem s25_10_512 : G33.spanB (G33.checked g25_10 l25_10) 512 128 = true := by decide +kernel

theorem s25_10_640 : G33.spanB (G33.checked g25_10 l25_10) 640 128 = true := by decide +kernel

theorem s25_10_768 : G33.spanB (G33.checked g25_10 l25_10) 768 128 = true := by decide +kernel

theorem s25_10_896 : G33.spanB (G33.checked g25_10 l25_10) 896 128 = true := by decide +kernel

theorem s25_10_1024 : G33.spanB (G33.checked g25_10 l25_10) 1024 128 = true := by decide +kernel

theorem s25_10_1152 : G33.spanB (G33.checked g25_10 l25_10) 1152 128 = true := by decide +kernel

theorem s25_10_1280 : G33.spanB (G33.checked g25_10 l25_10) 1280 128 = true := by decide +kernel

theorem s25_10_1408 : G33.spanB (G33.checked g25_10 l25_10) 1408 128 = true := by decide +kernel

theorem s25_10_1536 : G33.spanB (G33.checked g25_10 l25_10) 1536 128 = true := by decide +kernel

theorem e25_10 : ∀ j, j < 1664 → G33.checked g25_10 l25_10 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s25_10_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s25_10_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s25_10_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s25_10_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s25_10_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s25_10_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s25_10_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s25_10_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s25_10_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s25_10_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s25_10_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s25_10_1408 (by omega) (by omega)
  exact G33.readSpan s25_10_1536 (by omega) (by omega)

theorem shut25_10 : G33.Shut 11 (25, 10) :=
  G33.finish (G33.packCert g25_10 a25_10 e25_10) (by
    intro t ht
    simp [l25_10] at ht)

def g25_11 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 36777329870⟩,
  ⟨37, 31, 10, 51666259040⟩,
  ⟨61, 11, 9, 1899391567901773945⟩,
  ⟨61, 50, 9, 1492383756749522590⟩,
  ⟨73, 27, 9, 2728316738730371187913⟩,
  ⟨73, 46, 9, 3579957647053561934384⟩,
  ⟨97, 22, 9, 74079555823254701506482709184⟩,
  ⟨97, 75, 9, 85622268134334961732016779416⟩,
  ⟨109, 33, 8, 182690666163166435055457536868676⟩,
  ⟨109, 76, 8, 16642257227175271927845246105698⟩,
  ⟨157, 28, 8, 2677516908446715109978901400375893145193358808⟩,
  ⟨157, 129, 8, 31817634521110829614450408412600515248522403906⟩,
  ⟨181, 19, 8, 287343105163550515818892071806274020466577516697772200⟩,
  ⟨181, 162, 8, 425759920239926622052791789152678369543587003922125906⟩,
  ⟨193, 81, 8, 7271692053549842062725951341514963035555916926533989339912⟩,
  ⟨193, 112, 8, 1594571924638045708417998247802623241389784435123497815265⟩,
  ⟨229, 107, 7, 445300736412510206880743903107030139406681775611597699071257358314849⟩]

def l25_11 : List (Nat × Nat) := []

theorem a25_11 : (g25_11).all (G33.approved 25 11 11) = true := by decide +kernel

theorem s25_11_0 : G33.spanB (G33.checked g25_11 l25_11) 0 128 = true := by decide +kernel

theorem s25_11_128 : G33.spanB (G33.checked g25_11 l25_11) 128 128 = true := by decide +kernel

theorem s25_11_256 : G33.spanB (G33.checked g25_11 l25_11) 256 128 = true := by decide +kernel

theorem s25_11_384 : G33.spanB (G33.checked g25_11 l25_11) 384 128 = true := by decide +kernel

theorem s25_11_512 : G33.spanB (G33.checked g25_11 l25_11) 512 128 = true := by decide +kernel

theorem s25_11_640 : G33.spanB (G33.checked g25_11 l25_11) 640 128 = true := by decide +kernel

theorem s25_11_768 : G33.spanB (G33.checked g25_11 l25_11) 768 128 = true := by decide +kernel

theorem s25_11_896 : G33.spanB (G33.checked g25_11 l25_11) 896 128 = true := by decide +kernel

theorem s25_11_1024 : G33.spanB (G33.checked g25_11 l25_11) 1024 128 = true := by decide +kernel

theorem s25_11_1152 : G33.spanB (G33.checked g25_11 l25_11) 1152 128 = true := by decide +kernel

theorem s25_11_1280 : G33.spanB (G33.checked g25_11 l25_11) 1280 128 = true := by decide +kernel

theorem s25_11_1408 : G33.spanB (G33.checked g25_11 l25_11) 1408 128 = true := by decide +kernel

theorem s25_11_1536 : G33.spanB (G33.checked g25_11 l25_11) 1536 128 = true := by decide +kernel

theorem e25_11 : ∀ j, j < 1664 → G33.checked g25_11 l25_11 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s25_11_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s25_11_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s25_11_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s25_11_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s25_11_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s25_11_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s25_11_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s25_11_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s25_11_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s25_11_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s25_11_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s25_11_1408 (by omega) (by omega)
  exact G33.readSpan s25_11_1536 (by omega) (by omega)

theorem shut25_11 : G33.Shut 11 (25, 11) :=
  G33.finish (G33.packCert g25_11 a25_11 e25_11) (by
    intro t ht
    simp [l25_11] at ht)

def g25_12 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 1393975625⟩,
  ⟨37, 31, 10, 43420090939⟩,
  ⟨61, 11, 9, 2186671777297472330⟩,
  ⟨61, 50, 9, 480923568349519750⟩,
  ⟨73, 27, 9, 485785401994503840768⟩,
  ⟨73, 46, 9, 5017531991240971229513⟩,
  ⟨97, 22, 9, 261142373214653776867551298⟩,
  ⟨97, 75, 9, 93833281100068227480159357735⟩,
  ⟨109, 33, 8, 46933154005087037193667078863360⟩,
  ⟨109, 76, 8, 609428635648191612111003468475776⟩,
  ⟨157, 28, 8, 9038510245344620851761653413970217874957164842⟩,
  ⟨157, 129, 8, 4317068197956019883187370582238211855790708800⟩,
  ⟨181, 19, 8, 1031188104424605914750171306643681575751911148504526094⟩,
  ⟨181, 162, 8, 206715285457905217094445542095969743715462792555421929⟩,
  ⟨193, 81, 8, 1134251090606268201717482735286153570940106722058940198470⟩,
  ⟨193, 112, 8, 4128591626442738192085869227678310896527927667815927824844⟩,
  ⟨229, 107, 7, 257594200530695208043948206990096373663019219224465129464758140190948⟩,
  ⟨229, 122, 7, 220008518297740893364007098557582928744723818368250448361492891068065⟩,
  ⟨241, 64, 7, 817045288431940493862734632396368825185309891079069515762599914035480994⟩]

def l25_12 : List (Nat × Nat) := []

theorem a25_12 : (g25_12).all (G33.approved 25 12 11) = true := by decide +kernel

theorem s25_12_0 : G33.spanB (G33.checked g25_12 l25_12) 0 128 = true := by decide +kernel

theorem s25_12_128 : G33.spanB (G33.checked g25_12 l25_12) 128 128 = true := by decide +kernel

theorem s25_12_256 : G33.spanB (G33.checked g25_12 l25_12) 256 128 = true := by decide +kernel

theorem s25_12_384 : G33.spanB (G33.checked g25_12 l25_12) 384 128 = true := by decide +kernel

theorem s25_12_512 : G33.spanB (G33.checked g25_12 l25_12) 512 128 = true := by decide +kernel

theorem s25_12_640 : G33.spanB (G33.checked g25_12 l25_12) 640 128 = true := by decide +kernel

theorem s25_12_768 : G33.spanB (G33.checked g25_12 l25_12) 768 128 = true := by decide +kernel

theorem s25_12_896 : G33.spanB (G33.checked g25_12 l25_12) 896 128 = true := by decide +kernel

theorem s25_12_1024 : G33.spanB (G33.checked g25_12 l25_12) 1024 128 = true := by decide +kernel

theorem s25_12_1152 : G33.spanB (G33.checked g25_12 l25_12) 1152 128 = true := by decide +kernel

theorem s25_12_1280 : G33.spanB (G33.checked g25_12 l25_12) 1280 128 = true := by decide +kernel

theorem s25_12_1408 : G33.spanB (G33.checked g25_12 l25_12) 1408 128 = true := by decide +kernel

theorem s25_12_1536 : G33.spanB (G33.checked g25_12 l25_12) 1536 128 = true := by decide +kernel

theorem e25_12 : ∀ j, j < 1664 → G33.checked g25_12 l25_12 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s25_12_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s25_12_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s25_12_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s25_12_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s25_12_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s25_12_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s25_12_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s25_12_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s25_12_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s25_12_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s25_12_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s25_12_1408 (by omega) (by omega)
  exact G33.readSpan s25_12_1536 (by omega) (by omega)

theorem shut25_12 : G33.Shut 11 (25, 12) :=
  G33.finish (G33.packCert g25_12 a25_12 e25_12) (by
    intro t ht
    simp [l25_12] at ht)

def g25_13 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 10742514593⟩,
  ⟨37, 31, 10, 996165284⟩,
  ⟨61, 11, 9, 1764877223814909272⟩,
  ⟨61, 50, 9, 775161744931950820⟩,
  ⟨73, 27, 9, 2595568738776138860936⟩,
  ⟨73, 46, 9, 4983071160895038410896⟩,
  ⟨97, 22, 9, 9904172331765665814202315313⟩,
  ⟨97, 75, 9, 19849721686398993864824550211⟩,
  ⟨109, 33, 8, 14619146703561740464892956135684⟩,
  ⟨109, 76, 8, 474933490997117932069542332539581⟩,
  ⟨157, 28, 8, 52813857261836032503677703905384050680340676651⟩,
  ⟨157, 129, 8, 46484916998943597132005559233816440122684507802⟩,
  ⟨181, 19, 8, 957814211727318185185189221841780061153414264943861804⟩,
  ⟨181, 162, 8, 1641958194210281611418570084624750604671535269286251618⟩,
  ⟨193, 81, 8, 140254877008495243538408836411763580913535589627177449984⟩,
  ⟨193, 112, 8, 11184179023820482385353691666060568231328391688362501710984⟩,
  ⟨229, 107, 7, 232201731103506825005334136813895889594715477646742635087978098312133⟩,
  ⟨229, 122, 7, 328971358110649704027562254793890604893086217299054271344527064498197⟩]

def l25_13 : List (Nat × Nat) := []

theorem a25_13 : (g25_13).all (G33.approved 25 13 11) = true := by decide +kernel

theorem s25_13_0 : G33.spanB (G33.checked g25_13 l25_13) 0 128 = true := by decide +kernel

theorem s25_13_128 : G33.spanB (G33.checked g25_13 l25_13) 128 128 = true := by decide +kernel

theorem s25_13_256 : G33.spanB (G33.checked g25_13 l25_13) 256 128 = true := by decide +kernel

theorem s25_13_384 : G33.spanB (G33.checked g25_13 l25_13) 384 128 = true := by decide +kernel

theorem s25_13_512 : G33.spanB (G33.checked g25_13 l25_13) 512 128 = true := by decide +kernel

theorem s25_13_640 : G33.spanB (G33.checked g25_13 l25_13) 640 128 = true := by decide +kernel

theorem s25_13_768 : G33.spanB (G33.checked g25_13 l25_13) 768 128 = true := by decide +kernel

theorem s25_13_896 : G33.spanB (G33.checked g25_13 l25_13) 896 128 = true := by decide +kernel

theorem s25_13_1024 : G33.spanB (G33.checked g25_13 l25_13) 1024 128 = true := by decide +kernel

theorem s25_13_1152 : G33.spanB (G33.checked g25_13 l25_13) 1152 128 = true := by decide +kernel

theorem s25_13_1280 : G33.spanB (G33.checked g25_13 l25_13) 1280 128 = true := by decide +kernel

theorem s25_13_1408 : G33.spanB (G33.checked g25_13 l25_13) 1408 128 = true := by decide +kernel

theorem s25_13_1536 : G33.spanB (G33.checked g25_13 l25_13) 1536 128 = true := by decide +kernel

theorem e25_13 : ∀ j, j < 1664 → G33.checked g25_13 l25_13 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s25_13_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s25_13_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s25_13_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s25_13_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s25_13_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s25_13_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s25_13_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s25_13_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s25_13_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s25_13_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s25_13_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s25_13_1408 (by omega) (by omega)
  exact G33.readSpan s25_13_1536 (by omega) (by omega)

theorem shut25_13 : G33.Shut 11 (25, 13) :=
  G33.finish (G33.packCert g25_13 a25_13 e25_13) (by
    intro t ht
    simp [l25_13] at ht)

def g25_14 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 17822688022⟩,
  ⟨37, 31, 10, 38836324496⟩,
  ⟨61, 11, 9, 703134456154546388⟩,
  ⟨61, 50, 9, 604617091728933952⟩,
  ⟨73, 27, 9, 6450925638230548794⟩,
  ⟨73, 46, 9, 609089407597419709724⟩,
  ⟨97, 22, 9, 119483039480790704982183647105⟩,
  ⟨97, 75, 9, 32090653283933203044476453891⟩,
  ⟨109, 33, 8, 208081685603178895503005664149520⟩,
  ⟨109, 76, 8, 325431805614663872524353641168967⟩,
  ⟨157, 28, 8, 171365647387128615516524860307622982867351198097⟩,
  ⟨157, 129, 8, 55072561901212140906689924749499523144318287888⟩,
  ⟨181, 19, 8, 1248613468729825846373099453609319224995710911156733969⟩,
  ⟨181, 162, 8, 297892224377877365782636171597641836014993507527603338⟩,
  ⟨193, 81, 8, 3960312188184808484958376995345268527532291179759804664067⟩,
  ⟨193, 112, 8, 1646373153187566586321279369289237720475051084777770722386⟩,
  ⟨229, 107, 7, 1898123485152742033307254275204658932933193788013728519346869783964⟩]

def l25_14 : List (Nat × Nat) := []

theorem a25_14 : (g25_14).all (G33.approved 25 14 11) = true := by decide +kernel

theorem s25_14_0 : G33.spanB (G33.checked g25_14 l25_14) 0 128 = true := by decide +kernel

theorem s25_14_128 : G33.spanB (G33.checked g25_14 l25_14) 128 128 = true := by decide +kernel

theorem s25_14_256 : G33.spanB (G33.checked g25_14 l25_14) 256 128 = true := by decide +kernel

theorem s25_14_384 : G33.spanB (G33.checked g25_14 l25_14) 384 128 = true := by decide +kernel

theorem s25_14_512 : G33.spanB (G33.checked g25_14 l25_14) 512 128 = true := by decide +kernel

theorem s25_14_640 : G33.spanB (G33.checked g25_14 l25_14) 640 128 = true := by decide +kernel

theorem s25_14_768 : G33.spanB (G33.checked g25_14 l25_14) 768 128 = true := by decide +kernel

theorem s25_14_896 : G33.spanB (G33.checked g25_14 l25_14) 896 128 = true := by decide +kernel

theorem s25_14_1024 : G33.spanB (G33.checked g25_14 l25_14) 1024 128 = true := by decide +kernel

theorem s25_14_1152 : G33.spanB (G33.checked g25_14 l25_14) 1152 128 = true := by decide +kernel

theorem s25_14_1280 : G33.spanB (G33.checked g25_14 l25_14) 1280 128 = true := by decide +kernel

theorem s25_14_1408 : G33.spanB (G33.checked g25_14 l25_14) 1408 128 = true := by decide +kernel

theorem s25_14_1536 : G33.spanB (G33.checked g25_14 l25_14) 1536 128 = true := by decide +kernel

theorem e25_14 : ∀ j, j < 1664 → G33.checked g25_14 l25_14 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s25_14_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s25_14_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s25_14_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s25_14_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s25_14_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s25_14_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s25_14_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s25_14_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s25_14_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s25_14_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s25_14_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s25_14_1408 (by omega) (by omega)
  exact G33.readSpan s25_14_1536 (by omega) (by omega)

theorem shut25_14 : G33.Shut 11 (25, 14) :=
  G33.finish (G33.packCert g25_14 a25_14 e25_14) (by
    intro t ht
    simp [l25_14] at ht)

def g25_15 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 6648789004⟩,
  ⟨37, 31, 10, 68766995050⟩,
  ⟨61, 11, 9, 38299706551699844⟩,
  ⟨61, 50, 9, 1603271122103063098⟩,
  ⟨73, 27, 9, 4792717408779564237459⟩,
  ⟨73, 46, 9, 2808880319038849756872⟩,
  ⟨97, 22, 9, 79291575337552059552771213389⟩,
  ⟨97, 75, 9, 41671175102827201287595016456⟩,
  ⟨109, 33, 8, 336244874813032752188755113214258⟩,
  ⟨109, 76, 8, 41298085917313206044390311734685⟩,
  ⟨157, 28, 8, 48348716319575886385916301087668516671618385784⟩,
  ⟨157, 129, 8, 46757184767295398557402697608646787370013700284⟩,
  ⟨181, 19, 8, 2895015815181179545172378364644196132035365170318341208⟩,
  ⟨181, 162, 8, 59956689066190398027682362798980437434721620227785024⟩,
  ⟨193, 81, 8, 567407912678942012096987674719314212002048256311026516666⟩,
  ⟨193, 112, 8, 9656306152673759542483706051504056017605152948789871446480⟩,
  ⟨229, 107, 7, 33780710952133211790101518789482159828366339022481751695132747169859⟩]

def l25_15 : List (Nat × Nat) := []

theorem a25_15 : (g25_15).all (G33.approved 25 15 11) = true := by decide +kernel

theorem s25_15_0 : G33.spanB (G33.checked g25_15 l25_15) 0 128 = true := by decide +kernel

theorem s25_15_128 : G33.spanB (G33.checked g25_15 l25_15) 128 128 = true := by decide +kernel

theorem s25_15_256 : G33.spanB (G33.checked g25_15 l25_15) 256 128 = true := by decide +kernel

theorem s25_15_384 : G33.spanB (G33.checked g25_15 l25_15) 384 128 = true := by decide +kernel

theorem s25_15_512 : G33.spanB (G33.checked g25_15 l25_15) 512 128 = true := by decide +kernel

theorem s25_15_640 : G33.spanB (G33.checked g25_15 l25_15) 640 128 = true := by decide +kernel

theorem s25_15_768 : G33.spanB (G33.checked g25_15 l25_15) 768 128 = true := by decide +kernel

theorem s25_15_896 : G33.spanB (G33.checked g25_15 l25_15) 896 128 = true := by decide +kernel

theorem s25_15_1024 : G33.spanB (G33.checked g25_15 l25_15) 1024 128 = true := by decide +kernel

theorem s25_15_1152 : G33.spanB (G33.checked g25_15 l25_15) 1152 128 = true := by decide +kernel

theorem s25_15_1280 : G33.spanB (G33.checked g25_15 l25_15) 1280 128 = true := by decide +kernel

theorem s25_15_1408 : G33.spanB (G33.checked g25_15 l25_15) 1408 128 = true := by decide +kernel

theorem s25_15_1536 : G33.spanB (G33.checked g25_15 l25_15) 1536 128 = true := by decide +kernel

theorem e25_15 : ∀ j, j < 1664 → G33.checked g25_15 l25_15 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s25_15_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s25_15_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s25_15_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s25_15_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s25_15_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s25_15_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s25_15_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s25_15_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s25_15_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s25_15_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s25_15_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s25_15_1408 (by omega) (by omega)
  exact G33.readSpan s25_15_1536 (by omega) (by omega)

theorem shut25_15 : G33.Shut 11 (25, 15) :=
  G33.finish (G33.packCert g25_15 a25_15 e25_15) (by
    intro t ht
    simp [l25_15] at ht)

def g25_16 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 99053997589⟩,
  ⟨37, 31, 10, 109003164194⟩,
  ⟨61, 11, 9, 1662539082713792282⟩,
  ⟨61, 50, 9, 1063567616133453526⟩,
  ⟨73, 27, 9, 537558683001046698596⟩,
  ⟨73, 46, 9, 1921965336199653982274⟩,
  ⟨97, 22, 9, 63525885665597530656773505342⟩,
  ⟨97, 75, 9, 52167569383636682353371124818⟩,
  ⟨109, 33, 8, 83670597992894213152881155074425⟩,
  ⟨109, 76, 8, 83707049769393075452886712715816⟩,
  ⟨157, 28, 8, 168599651255192377810703250106842277824866993305⟩,
  ⟨157, 129, 8, 139525372363633062742953753221887330083244627012⟩,
  ⟨181, 19, 8, 682916611129769319596486826499229154234765346908709082⟩,
  ⟨181, 162, 8, 1563266729340935691395186893626964416383093639095621152⟩,
  ⟨193, 81, 8, 2480349367389681202485897854472609757436309102024687501456⟩,
  ⟨193, 112, 8, 35999113512425496275379812610112742159802284917794567808⟩,
  ⟨229, 107, 7, 208098747151491922513702718692469984218292244177861468723768453568738⟩]

def l25_16 : List (Nat × Nat) := []

theorem a25_16 : (g25_16).all (G33.approved 25 16 11) = true := by decide +kernel

theorem s25_16_0 : G33.spanB (G33.checked g25_16 l25_16) 0 128 = true := by decide +kernel

theorem s25_16_128 : G33.spanB (G33.checked g25_16 l25_16) 128 128 = true := by decide +kernel

theorem s25_16_256 : G33.spanB (G33.checked g25_16 l25_16) 256 128 = true := by decide +kernel

theorem s25_16_384 : G33.spanB (G33.checked g25_16 l25_16) 384 128 = true := by decide +kernel

theorem s25_16_512 : G33.spanB (G33.checked g25_16 l25_16) 512 128 = true := by decide +kernel

theorem s25_16_640 : G33.spanB (G33.checked g25_16 l25_16) 640 128 = true := by decide +kernel

theorem s25_16_768 : G33.spanB (G33.checked g25_16 l25_16) 768 128 = true := by decide +kernel

theorem s25_16_896 : G33.spanB (G33.checked g25_16 l25_16) 896 128 = true := by decide +kernel

theorem s25_16_1024 : G33.spanB (G33.checked g25_16 l25_16) 1024 128 = true := by decide +kernel

theorem s25_16_1152 : G33.spanB (G33.checked g25_16 l25_16) 1152 128 = true := by decide +kernel

theorem s25_16_1280 : G33.spanB (G33.checked g25_16 l25_16) 1280 128 = true := by decide +kernel

theorem s25_16_1408 : G33.spanB (G33.checked g25_16 l25_16) 1408 128 = true := by decide +kernel

theorem s25_16_1536 : G33.spanB (G33.checked g25_16 l25_16) 1536 128 = true := by decide +kernel

theorem e25_16 : ∀ j, j < 1664 → G33.checked g25_16 l25_16 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s25_16_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s25_16_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s25_16_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s25_16_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s25_16_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s25_16_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s25_16_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s25_16_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s25_16_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s25_16_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s25_16_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s25_16_1408 (by omega) (by omega)
  exact G33.readSpan s25_16_1536 (by omega) (by omega)

theorem shut25_16 : G33.Shut 11 (25, 16) :=
  G33.finish (G33.packCert g25_16 a25_16 e25_16) (by
    intro t ht
    simp [l25_16] at ht)

end QEG
