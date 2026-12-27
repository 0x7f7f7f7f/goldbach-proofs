import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 22+19i, 22+20i, 22+21i, 22+22i, 23+0i, 23+1i, 23+2i, 23+3i, 23+4i, 23+5i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g22_19 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 46006609920⟩,
  ⟨37, 31, 10, 16743794376⟩,
  ⟨61, 11, 9, 217268926794037552⟩,
  ⟨61, 50, 9, 703134456154546388⟩,
  ⟨73, 27, 9, 2071387388616267469833⟩,
  ⟨73, 46, 9, 3579957647053561934384⟩,
  ⟨97, 22, 9, 93833281100068227480159357735⟩,
  ⟨97, 75, 9, 79385334689752081963403720601⟩,
  ⟨109, 33, 8, 165609965215303046218118834755920⟩,
  ⟨109, 76, 8, 334680199941382779427446386383384⟩,
  ⟨157, 28, 8, 51522389374039025155333607042327527384168544530⟩,
  ⟨157, 129, 8, 50378809963565630851629452921562456146900428145⟩,
  ⟨181, 19, 8, 6151463832858578950041964164737853888053313348312230⟩,
  ⟨181, 162, 8, 1538644023625034627948257590240039737542708164906225670⟩,
  ⟨193, 81, 8, 245991774386361312126891803171606780078417923834562268176⟩,
  ⟨193, 112, 8, 3200642567499071051159648242524581474345761425140964926597⟩,
  ⟨229, 107, 7, 605128143206739973698281226436356990920251989690310708120620544950834⟩,
  ⟨229, 122, 7, 595034623408107814493937832765341916247414461503523387489481005320304⟩]

def l22_19 : List (Nat × Nat) := []

theorem a22_19 : (g22_19).all (G33.approved 22 19 11) = true := by decide +kernel

theorem s22_19_0 : G33.spanB (G33.checked g22_19 l22_19) 0 128 = true := by decide +kernel

theorem s22_19_128 : G33.spanB (G33.checked g22_19 l22_19) 128 128 = true := by decide +kernel

theorem s22_19_256 : G33.spanB (G33.checked g22_19 l22_19) 256 128 = true := by decide +kernel

theorem s22_19_384 : G33.spanB (G33.checked g22_19 l22_19) 384 128 = true := by decide +kernel

theorem s22_19_512 : G33.spanB (G33.checked g22_19 l22_19) 512 128 = true := by decide +kernel

theorem s22_19_640 : G33.spanB (G33.checked g22_19 l22_19) 640 128 = true := by decide +kernel

theorem s22_19_768 : G33.spanB (G33.checked g22_19 l22_19) 768 128 = true := by decide +kernel

theorem s22_19_896 : G33.spanB (G33.checked g22_19 l22_19) 896 128 = true := by decide +kernel

theorem s22_19_1024 : G33.spanB (G33.checked g22_19 l22_19) 1024 128 = true := by decide +kernel

theorem s22_19_1152 : G33.spanB (G33.checked g22_19 l22_19) 1152 128 = true := by decide +kernel

theorem s22_19_1280 : G33.spanB (G33.checked g22_19 l22_19) 1280 128 = true := by decide +kernel

theorem s22_19_1408 : G33.spanB (G33.checked g22_19 l22_19) 1408 128 = true := by decide +kernel

theorem s22_19_1536 : G33.spanB (G33.checked g22_19 l22_19) 1536 128 = true := by decide +kernel

theorem e22_19 : ∀ j, j < 1664 → G33.checked g22_19 l22_19 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s22_19_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s22_19_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s22_19_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s22_19_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s22_19_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s22_19_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s22_19_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s22_19_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s22_19_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s22_19_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s22_19_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s22_19_1408 (by omega) (by omega)
  exact G33.readSpan s22_19_1536 (by omega) (by omega)

theorem shut22_19 : G33.Shut 11 (22, 19) :=
  G33.finish (G33.packCert g22_19 a22_19 e22_19) (by
    intro t ht
    simp [l22_19] at ht)

def g22_20 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 64961474661⟩,
  ⟨37, 31, 10, 52078859674⟩,
  ⟨61, 11, 9, 1762044358076399688⟩,
  ⟨61, 50, 9, 1764877223814909272⟩,
  ⟨73, 27, 9, 120606546741086521527⟩,
  ⟨73, 46, 9, 5017531991240971229513⟩,
  ⟨97, 22, 9, 85622268134334961732016779416⟩,
  ⟨97, 75, 9, 82703222778294630267965083657⟩,
  ⟨109, 33, 8, 163247189732901579739091899412482⟩,
  ⟨109, 76, 8, 111802857565338404018058686931137⟩,
  ⟨157, 28, 8, 10834248528147444827066023000016749891110966493⟩,
  ⟨157, 129, 8, 137158370432113892182059965268290756688712509513⟩,
  ⟨181, 19, 8, 440520138624274294130209803831965941829581617350449425⟩,
  ⟨181, 162, 8, 1749781751203194839966020213955963375300006446606870536⟩,
  ⟨193, 81, 8, 11003707437482022211095715454161347508715364961474752070664⟩,
  ⟨193, 112, 8, 10038810034455471119810079875965810777545487795758385262932⟩,
  ⟨229, 107, 7, 707922595629754247599733646345655640896294017118907120037393280901197⟩]

def l22_20 : List (Nat × Nat) := []

theorem a22_20 : (g22_20).all (G33.approved 22 20 11) = true := by decide +kernel

theorem s22_20_0 : G33.spanB (G33.checked g22_20 l22_20) 0 128 = true := by decide +kernel

theorem s22_20_128 : G33.spanB (G33.checked g22_20 l22_20) 128 128 = true := by decide +kernel

theorem s22_20_256 : G33.spanB (G33.checked g22_20 l22_20) 256 128 = true := by decide +kernel

theorem s22_20_384 : G33.spanB (G33.checked g22_20 l22_20) 384 128 = true := by decide +kernel

theorem s22_20_512 : G33.spanB (G33.checked g22_20 l22_20) 512 128 = true := by decide +kernel

theorem s22_20_640 : G33.spanB (G33.checked g22_20 l22_20) 640 128 = true := by decide +kernel

theorem s22_20_768 : G33.spanB (G33.checked g22_20 l22_20) 768 128 = true := by decide +kernel

theorem s22_20_896 : G33.spanB (G33.checked g22_20 l22_20) 896 128 = true := by decide +kernel

theorem s22_20_1024 : G33.spanB (G33.checked g22_20 l22_20) 1024 128 = true := by decide +kernel

theorem s22_20_1152 : G33.spanB (G33.checked g22_20 l22_20) 1152 128 = true := by decide +kernel

theorem s22_20_1280 : G33.spanB (G33.checked g22_20 l22_20) 1280 128 = true := by decide +kernel

theorem s22_20_1408 : G33.spanB (G33.checked g22_20 l22_20) 1408 128 = true := by decide +kernel

theorem s22_20_1536 : G33.spanB (G33.checked g22_20 l22_20) 1536 128 = true := by decide +kernel

theorem e22_20 : ∀ j, j < 1664 → G33.checked g22_20 l22_20 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s22_20_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s22_20_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s22_20_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s22_20_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s22_20_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s22_20_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s22_20_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s22_20_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s22_20_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s22_20_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s22_20_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s22_20_1408 (by omega) (by omega)
  exact G33.readSpan s22_20_1536 (by omega) (by omega)

theorem shut22_20 : G33.Shut 11 (22, 20) :=
  G33.finish (G33.packCert g22_20 a22_20 e22_20) (by
    intro t ht
    simp [l22_20] at ht)

def g22_21 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 71613566275⟩,
  ⟨37, 31, 10, 13043770690⟩,
  ⟨61, 11, 9, 1000934938590421703⟩,
  ⟨61, 50, 9, 2186671777297472330⟩,
  ⟨73, 27, 9, 2704211633350644011086⟩,
  ⟨73, 46, 9, 4983071160895038410896⟩,
  ⟨97, 22, 9, 85041967743663665161590943933⟩,
  ⟨97, 75, 9, 124807103836035010787583079379⟩,
  ⟨109, 33, 8, 182690666163166435055457536868676⟩,
  ⟨109, 76, 8, 492571086474707018172565221574881⟩,
  ⟨157, 28, 8, 253109451623979422855683630893211514248070214⟩,
  ⟨157, 129, 8, 931431159247462068624610321092498711672893632⟩,
  ⟨181, 19, 8, 96085346683763343331007303114815000419006472619820037⟩,
  ⟨181, 162, 8, 677631818506780910068673105407840271305851514321484314⟩,
  ⟨193, 81, 8, 4807869625545983342390723997555647839594174782314836394547⟩,
  ⟨193, 112, 8, 7895515830508997807818709571966378424963373891595595844416⟩,
  ⟨229, 107, 7, 661478139363519580455892603853664373135332214568791510840561054528513⟩,
  ⟨229, 122, 7, 262941935662416055648801742954834682782612587960782126256343824211044⟩]

def l22_21 : List (Nat × Nat) := []

theorem a22_21 : (g22_21).all (G33.approved 22 21 11) = true := by decide +kernel

theorem s22_21_0 : G33.spanB (G33.checked g22_21 l22_21) 0 128 = true := by decide +kernel

theorem s22_21_128 : G33.spanB (G33.checked g22_21 l22_21) 128 128 = true := by decide +kernel

theorem s22_21_256 : G33.spanB (G33.checked g22_21 l22_21) 256 128 = true := by decide +kernel

theorem s22_21_384 : G33.spanB (G33.checked g22_21 l22_21) 384 128 = true := by decide +kernel

theorem s22_21_512 : G33.spanB (G33.checked g22_21 l22_21) 512 128 = true := by decide +kernel

theorem s22_21_640 : G33.spanB (G33.checked g22_21 l22_21) 640 128 = true := by decide +kernel

theorem s22_21_768 : G33.spanB (G33.checked g22_21 l22_21) 768 128 = true := by decide +kernel

theorem s22_21_896 : G33.spanB (G33.checked g22_21 l22_21) 896 128 = true := by decide +kernel

theorem s22_21_1024 : G33.spanB (G33.checked g22_21 l22_21) 1024 128 = true := by decide +kernel

theorem s22_21_1152 : G33.spanB (G33.checked g22_21 l22_21) 1152 128 = true := by decide +kernel

theorem s22_21_1280 : G33.spanB (G33.checked g22_21 l22_21) 1280 128 = true := by decide +kernel

theorem s22_21_1408 : G33.spanB (G33.checked g22_21 l22_21) 1408 128 = true := by decide +kernel

theorem s22_21_1536 : G33.spanB (G33.checked g22_21 l22_21) 1536 128 = true := by decide +kernel

theorem e22_21 : ∀ j, j < 1664 → G33.checked g22_21 l22_21 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s22_21_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s22_21_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s22_21_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s22_21_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s22_21_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s22_21_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s22_21_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s22_21_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s22_21_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s22_21_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s22_21_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s22_21_1408 (by omega) (by omega)
  exact G33.readSpan s22_21_1536 (by omega) (by omega)

theorem shut22_21 : G33.Shut 11 (22, 21) :=
  G33.finish (G33.packCert g22_21 a22_21 e22_21) (by
    intro t ht
    simp [l22_21] at ht)

def g22_22 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 40863007037⟩,
  ⟨37, 31, 10, 9848526983⟩,
  ⟨61, 11, 9, 669374406688763217⟩,
  ⟨61, 50, 9, 1899391567901773945⟩,
  ⟨73, 27, 9, 4769709749097488486942⟩,
  ⟨73, 46, 9, 609089407597419709724⟩,
  ⟨97, 22, 9, 45058142330897661074510271752⟩,
  ⟨97, 75, 9, 31014698012442837261041685666⟩,
  ⟨109, 33, 8, 46933154005087037193667078863360⟩,
  ⟨109, 76, 8, 187874816465361356768785197302114⟩,
  ⟨157, 28, 8, 25872378932048817704008294020171332603486964292⟩,
  ⟨157, 129, 8, 26552001849158782845212990322110844904469252232⟩,
  ⟨181, 19, 8, 2601254186956860402887215017921013918381479510986104904⟩,
  ⟨181, 162, 8, 808497592943986612962760419347855823932221679981303904⟩,
  ⟨193, 81, 8, 5253999476249732731112787942378375291058394512908539429587⟩,
  ⟨193, 112, 8, 6494800004831506968033750453559156985278536602319003425641⟩,
  ⟨229, 107, 7, 233296345443554189543127084351977083425603678356932899235896228152261⟩,
  ⟨229, 122, 7, 241053461111954850455250303942262392256349931966257630545721271897669⟩,
  ⟨241, 64, 7, 1413098437567146961128177523524106632196546181142892954937760880359865636⟩,
  ⟨241, 177, 7, 891210329890804632095010289592139155104146488480630612204969174026555934⟩,
  ⟨277, 60, 7, 36557044578047949132068064115402071714252929605351883529185256091585361266731477260⟩,
  ⟨277, 217, 7, 139736851636306060190449056436967828570682442691022051175552015520679936165185474336⟩,
  ⟨313, 25, 7, 1191283506156389827437703477737812928333928871125360371713517270301594804771798774531091467030⟩]

def l22_22 : List (Nat × Nat) := []

theorem a22_22 : (g22_22).all (G33.approved 22 22 11) = true := by decide +kernel

theorem s22_22_0 : G33.spanB (G33.checked g22_22 l22_22) 0 128 = true := by decide +kernel

theorem s22_22_128 : G33.spanB (G33.checked g22_22 l22_22) 128 128 = true := by decide +kernel

theorem s22_22_256 : G33.spanB (G33.checked g22_22 l22_22) 256 128 = true := by decide +kernel

theorem s22_22_384 : G33.spanB (G33.checked g22_22 l22_22) 384 128 = true := by decide +kernel

theorem s22_22_512 : G33.spanB (G33.checked g22_22 l22_22) 512 128 = true := by decide +kernel

theorem s22_22_640 : G33.spanB (G33.checked g22_22 l22_22) 640 128 = true := by decide +kernel

theorem s22_22_768 : G33.spanB (G33.checked g22_22 l22_22) 768 128 = true := by decide +kernel

theorem s22_22_896 : G33.spanB (G33.checked g22_22 l22_22) 896 128 = true := by decide +kernel

theorem s22_22_1024 : G33.spanB (G33.checked g22_22 l22_22) 1024 128 = true := by decide +kernel

theorem s22_22_1152 : G33.spanB (G33.checked g22_22 l22_22) 1152 128 = true := by decide +kernel

theorem s22_22_1280 : G33.spanB (G33.checked g22_22 l22_22) 1280 128 = true := by decide +kernel

theorem s22_22_1408 : G33.spanB (G33.checked g22_22 l22_22) 1408 128 = true := by decide +kernel

theorem s22_22_1536 : G33.spanB (G33.checked g22_22 l22_22) 1536 128 = true := by decide +kernel

theorem e22_22 : ∀ j, j < 1664 → G33.checked g22_22 l22_22 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s22_22_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s22_22_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s22_22_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s22_22_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s22_22_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s22_22_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s22_22_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s22_22_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s22_22_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s22_22_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s22_22_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s22_22_1408 (by omega) (by omega)
  exact G33.readSpan s22_22_1536 (by omega) (by omega)

theorem shut22_22 : G33.Shut 11 (22, 22) :=
  G33.finish (G33.packCert g22_22 a22_22 e22_22) (by
    intro t ht
    simp [l22_22] at ht)

def g23_0 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 1393975625⟩,
  ⟨37, 31, 10, 1393975625⟩,
  ⟨61, 11, 9, 955159924716972899⟩,
  ⟨61, 50, 9, 955159924716972899⟩,
  ⟨73, 27, 9, 1939225320601191276686⟩,
  ⟨73, 46, 9, 1939225320601191276686⟩,
  ⟨97, 22, 9, 31014698012442837261041685666⟩,
  ⟨97, 75, 9, 31014698012442837261041685666⟩,
  ⟨109, 33, 8, 412522483768480279127951012797665⟩,
  ⟨109, 76, 8, 412522483768480279127951012797665⟩,
  ⟨157, 28, 8, 69138146639136521150107590202821269607917376525⟩,
  ⟨157, 129, 8, 69138146639136521150107590202821269607917376525⟩,
  ⟨181, 19, 8, 1538644023625034627948257590240039737542708164906225670⟩,
  ⟨181, 162, 8, 1538644023625034627948257590240039737542708164906225670⟩,
  ⟨193, 81, 8, 2241095542755659582065314616306997790063776593246754184259⟩,
  ⟨193, 112, 8, 2241095542755659582065314616306997790063776593246754184259⟩,
  ⟨229, 107, 7, 434031500828921230760096163719204974922958075769795232191939222873128⟩,
  ⟨229, 122, 7, 434031500828921230760096163719204974922958075769795232191939222873128⟩,
  ⟨241, 64, 7, 885264190530966142852859448644076044463039194877310000529737772571857553⟩]

def l23_0 : List (Nat × Nat) := []

theorem a23_0 : (g23_0).all (G33.approved 23 0 11) = true := by decide +kernel

theorem s23_0_0 : G33.spanB (G33.checked g23_0 l23_0) 0 128 = true := by decide +kernel

theorem s23_0_128 : G33.spanB (G33.checked g23_0 l23_0) 128 128 = true := by decide +kernel

theorem s23_0_256 : G33.spanB (G33.checked g23_0 l23_0) 256 128 = true := by decide +kernel

theorem s23_0_384 : G33.spanB (G33.checked g23_0 l23_0) 384 128 = true := by decide +kernel

theorem s23_0_512 : G33.spanB (G33.checked g23_0 l23_0) 512 128 = true := by decide +kernel

theorem s23_0_640 : G33.spanB (G33.checked g23_0 l23_0) 640 128 = true := by decide +kernel

theorem s23_0_768 : G33.spanB (G33.checked g23_0 l23_0) 768 128 = true := by decide +kernel

theorem s23_0_896 : G33.spanB (G33.checked g23_0 l23_0) 896 128 = true := by decide +kernel

theorem s23_0_1024 : G33.spanB (G33.checked g23_0 l23_0) 1024 128 = true := by decide +kernel

theorem s23_0_1152 : G33.spanB (G33.checked g23_0 l23_0) 1152 128 = true := by decide +kernel

theorem s23_0_1280 : G33.spanB (G33.checked g23_0 l23_0) 1280 128 = true := by decide +kernel

theorem s23_0_1408 : G33.spanB (G33.checked g23_0 l23_0) 1408 128 = true := by decide +kernel

theorem s23_0_1536 : G33.spanB (G33.checked g23_0 l23_0) 1536 128 = true := by decide +kernel

theorem e23_0 : ∀ j, j < 1664 → G33.checked g23_0 l23_0 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s23_0_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s23_0_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s23_0_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s23_0_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s23_0_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s23_0_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s23_0_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s23_0_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s23_0_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s23_0_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s23_0_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s23_0_1408 (by omega) (by omega)
  exact G33.readSpan s23_0_1536 (by omega) (by omega)

theorem shut23_0 : G33.Shut 11 (23, 0) :=
  G33.finish (G33.packCert g23_0 a23_0 e23_0) (by
    intro t ht
    simp [l23_0] at ht)

def g23_1 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 10742514593⟩,
  ⟨37, 31, 10, 36777329870⟩,
  ⟨61, 11, 9, 288618383766719267⟩,
  ⟨61, 50, 9, 950596522229808⟩,
  ⟨73, 27, 9, 8339802586311690293848⟩,
  ⟨73, 46, 9, 1721965954347017982722⟩,
  ⟨97, 22, 9, 124807103836035010787583079379⟩,
  ⟨97, 75, 9, 75573892214834200191837556003⟩,
  ⟨109, 33, 8, 418649968486022692532834208370786⟩,
  ⟨109, 76, 8, 348736702265949089667020365324992⟩,
  ⟨157, 28, 8, 60594959039757944029283750801999348676381721154⟩,
  ⟨157, 129, 8, 17171760983789924414197347742219294884913602590⟩,
  ⟨181, 19, 8, 829983118426033496467124721666344907769751850217588705⟩,
  ⟨181, 162, 8, 1749781751203194839966020213955963375300006446606870536⟩,
  ⟨193, 81, 8, 8003252616260083938437277996488516459415358028175700754437⟩,
  ⟨193, 112, 8, 276358340285212857102175375908041801963690698348133744906⟩,
  ⟨229, 107, 7, 9267596060904066314311512629758290806172169874869157439285132108898⟩,
  ⟨229, 122, 7, 12701663151847732310377708805173118076749329357549389127887219669141⟩,
  ⟨241, 64, 7, 133546529022194187350036256668378194947179939098057510680529269748503769⟩,
  ⟨241, 177, 7, 3323100933589785022535134668176560605524208778695370099962144991098200275⟩,
  ⟨277, 60, 7, 133748207379390731613108622262806128419591200288014771596824969138671972291153243948⟩]

def l23_1 : List (Nat × Nat) := []

theorem a23_1 : (g23_1).all (G33.approved 23 1 11) = true := by decide +kernel

theorem s23_1_0 : G33.spanB (G33.checked g23_1 l23_1) 0 128 = true := by decide +kernel

theorem s23_1_128 : G33.spanB (G33.checked g23_1 l23_1) 128 128 = true := by decide +kernel

theorem s23_1_256 : G33.spanB (G33.checked g23_1 l23_1) 256 128 = true := by decide +kernel

theorem s23_1_384 : G33.spanB (G33.checked g23_1 l23_1) 384 128 = true := by decide +kernel

theorem s23_1_512 : G33.spanB (G33.checked g23_1 l23_1) 512 128 = true := by decide +kernel

theorem s23_1_640 : G33.spanB (G33.checked g23_1 l23_1) 640 128 = true := by decide +kernel

theorem s23_1_768 : G33.spanB (G33.checked g23_1 l23_1) 768 128 = true := by decide +kernel

theorem s23_1_896 : G33.spanB (G33.checked g23_1 l23_1) 896 128 = true := by decide +kernel

theorem s23_1_1024 : G33.spanB (G33.checked g23_1 l23_1) 1024 128 = true := by decide +kernel

theorem s23_1_1152 : G33.spanB (G33.checked g23_1 l23_1) 1152 128 = true := by decide +kernel

theorem s23_1_1280 : G33.spanB (G33.checked g23_1 l23_1) 1280 128 = true := by decide +kernel

theorem s23_1_1408 : G33.spanB (G33.checked g23_1 l23_1) 1408 128 = true := by decide +kernel

theorem s23_1_1536 : G33.spanB (G33.checked g23_1 l23_1) 1536 128 = true := by decide +kernel

theorem e23_1 : ∀ j, j < 1664 → G33.checked g23_1 l23_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s23_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s23_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s23_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s23_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s23_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s23_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s23_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s23_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s23_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s23_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s23_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s23_1_1408 (by omega) (by omega)
  exact G33.readSpan s23_1_1536 (by omega) (by omega)

theorem shut23_1 : G33.Shut 11 (23, 1) :=
  G33.finish (G33.packCert g23_1 a23_1 e23_1) (by
    intro t ht
    simp [l23_1] at ht)

def g23_2 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 17822688022⟩,
  ⟨37, 31, 10, 18260110379⟩,
  ⟨61, 11, 9, 1373745221078200328⟩,
  ⟨61, 50, 9, 882714377284879939⟩,
  ⟨73, 27, 9, 4780626548345253554920⟩,
  ⟨73, 46, 9, 4870491368889959854168⟩,
  ⟨97, 22, 9, 82703222778294630267965083657⟩,
  ⟨97, 75, 9, 20631850488791403607442564644⟩,
  ⟨109, 33, 8, 123608119730747906220096810254536⟩,
  ⟨109, 76, 8, 20158884132999307469591362609249⟩,
  ⟨157, 28, 8, 95046494888477193679096393956387917927874877193⟩,
  ⟨157, 129, 8, 86672544322805049545506290753727260758884246066⟩,
  ⟨181, 19, 8, 24988756246849090777736397533163361998864852236485126⟩,
  ⟨181, 162, 8, 677631818506780910068673105407840271305851514321484314⟩,
  ⟨193, 81, 8, 5308661196942310149702319988624384299591587488759710223011⟩,
  ⟨193, 112, 8, 4174231846960473948453543516639639825914012515814518905446⟩]

def l23_2 : List (Nat × Nat) := []

theorem a23_2 : (g23_2).all (G33.approved 23 2 11) = true := by decide +kernel

theorem s23_2_0 : G33.spanB (G33.checked g23_2 l23_2) 0 128 = true := by decide +kernel

theorem s23_2_128 : G33.spanB (G33.checked g23_2 l23_2) 128 128 = true := by decide +kernel

theorem s23_2_256 : G33.spanB (G33.checked g23_2 l23_2) 256 128 = true := by decide +kernel

theorem s23_2_384 : G33.spanB (G33.checked g23_2 l23_2) 384 128 = true := by decide +kernel

theorem s23_2_512 : G33.spanB (G33.checked g23_2 l23_2) 512 128 = true := by decide +kernel

theorem s23_2_640 : G33.spanB (G33.checked g23_2 l23_2) 640 128 = true := by decide +kernel

theorem s23_2_768 : G33.spanB (G33.checked g23_2 l23_2) 768 128 = true := by decide +kernel

theorem s23_2_896 : G33.spanB (G33.checked g23_2 l23_2) 896 128 = true := by decide +kernel

theorem s23_2_1024 : G33.spanB (G33.checked g23_2 l23_2) 1024 128 = true := by decide +kernel

theorem s23_2_1152 : G33.spanB (G33.checked g23_2 l23_2) 1152 128 = true := by decide +kernel

theorem s23_2_1280 : G33.spanB (G33.checked g23_2 l23_2) 1280 128 = true := by decide +kernel

theorem s23_2_1408 : G33.spanB (G33.checked g23_2 l23_2) 1408 128 = true := by decide +kernel

theorem s23_2_1536 : G33.spanB (G33.checked g23_2 l23_2) 1536 128 = true := by decide +kernel

theorem e23_2 : ∀ j, j < 1664 → G33.checked g23_2 l23_2 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s23_2_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s23_2_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s23_2_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s23_2_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s23_2_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s23_2_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s23_2_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s23_2_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s23_2_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s23_2_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s23_2_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s23_2_1408 (by omega) (by omega)
  exact G33.readSpan s23_2_1536 (by omega) (by omega)

theorem shut23_2 : G33.Shut 11 (23, 2) :=
  G33.finish (G33.packCert g23_2 a23_2 e23_2) (by
    intro t ht
    simp [l23_2] at ht)

def g23_3 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 6648789004⟩,
  ⟨37, 31, 10, 29356015634⟩,
  ⟨61, 11, 9, 1752474268973154392⟩,
  ⟨61, 50, 9, 38299293966401668⟩,
  ⟨73, 27, 9, 1921965336199653982274⟩,
  ⟨73, 46, 9, 1435640605801000896612⟩,
  ⟨97, 22, 9, 79385334689752081963403720601⟩,
  ⟨97, 75, 9, 95143076018432509207541579824⟩,
  ⟨109, 33, 8, 507080199585290615445975003562138⟩,
  ⟨109, 76, 8, 578049364083911042617880516756371⟩,
  ⟨157, 28, 8, 24985381199872894198717935913135973498011910958⟩,
  ⟨157, 129, 8, 29640512005498096571859009953190306038293761034⟩,
  ⟨181, 19, 8, 98132911268077969671666835421135156374143831973118466⟩,
  ⟨181, 162, 8, 808497592943986612962760419347855823932221679981303904⟩,
  ⟨193, 81, 8, 768272828934573505858145617370652124589276702792607190566⟩,
  ⟨193, 112, 8, 3250450894832917822237885447861523466068382073291394270469⟩,
  ⟨229, 107, 7, 220008518297740893364007098557582928744723818368250448361492891068065⟩]

def l23_3 : List (Nat × Nat) := []

theorem a23_3 : (g23_3).all (G33.approved 23 3 11) = true := by decide +kernel

theorem s23_3_0 : G33.spanB (G33.checked g23_3 l23_3) 0 128 = true := by decide +kernel

theorem s23_3_128 : G33.spanB (G33.checked g23_3 l23_3) 128 128 = true := by decide +kernel

theorem s23_3_256 : G33.spanB (G33.checked g23_3 l23_3) 256 128 = true := by decide +kernel

theorem s23_3_384 : G33.spanB (G33.checked g23_3 l23_3) 384 128 = true := by decide +kernel

theorem s23_3_512 : G33.spanB (G33.checked g23_3 l23_3) 512 128 = true := by decide +kernel

theorem s23_3_640 : G33.spanB (G33.checked g23_3 l23_3) 640 128 = true := by decide +kernel

theorem s23_3_768 : G33.spanB (G33.checked g23_3 l23_3) 768 128 = true := by decide +kernel

theorem s23_3_896 : G33.spanB (G33.checked g23_3 l23_3) 896 128 = true := by decide +kernel

theorem s23_3_1024 : G33.spanB (G33.checked g23_3 l23_3) 1024 128 = true := by decide +kernel

theorem s23_3_1152 : G33.spanB (G33.checked g23_3 l23_3) 1152 128 = true := by decide +kernel

theorem s23_3_1280 : G33.spanB (G33.checked g23_3 l23_3) 1280 128 = true := by decide +kernel

theorem s23_3_1408 : G33.spanB (G33.checked g23_3 l23_3) 1408 128 = true := by decide +kernel

theorem s23_3_1536 : G33.spanB (G33.checked g23_3 l23_3) 1536 128 = true := by decide +kernel

theorem e23_3 : ∀ j, j < 1664 → G33.checked g23_3 l23_3 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s23_3_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s23_3_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s23_3_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s23_3_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s23_3_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s23_3_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s23_3_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s23_3_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s23_3_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s23_3_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s23_3_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s23_3_1408 (by omega) (by omega)
  exact G33.readSpan s23_3_1536 (by omega) (by omega)

theorem shut23_3 : G33.Shut 11 (23, 3) :=
  G33.finish (G33.packCert g23_3 a23_3 e23_3) (by
    intro t ht
    simp [l23_3] at ht)

def g23_4 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 99053997589⟩,
  ⟨37, 31, 10, 104258352273⟩,
  ⟨61, 11, 9, 72058043671751936⟩,
  ⟨61, 50, 9, 921013671251281606⟩,
  ⟨73, 27, 9, 2808880319038849756872⟩,
  ⟨73, 46, 9, 4178775910927485927952⟩,
  ⟨97, 22, 9, 20440678486120149003908060548⟩,
  ⟨97, 75, 9, 56964747322276977756544207374⟩,
  ⟨109, 33, 8, 53917327995385081034756955817927⟩,
  ⟨109, 76, 8, 529894126590076699003748065411351⟩,
  ⟨157, 28, 8, 108662843486399713077484472414128347424741377668⟩,
  ⟨157, 129, 8, 50048737388294817614183442593198515292271065878⟩,
  ⟨181, 19, 8, 1006460603080448808958751861107683001144582321903575819⟩,
  ⟨181, 162, 8, 503423014414298073017204255576087166807972859082702896⟩,
  ⟨193, 81, 8, 279012972286883631094957169053542765567984353284623704645⟩,
  ⟨193, 112, 8, 151393844935268358995283470807033075396559343646140533040⟩,
  ⟨229, 107, 7, 566475352458703140904054201846183126045429155404920673077286028781204⟩,
  ⟨229, 122, 7, 548506770220907941066318437348400008414381700888455578911981118173263⟩]

def l23_4 : List (Nat × Nat) := []

theorem a23_4 : (g23_4).all (G33.approved 23 4 11) = true := by decide +kernel

theorem s23_4_0 : G33.spanB (G33.checked g23_4 l23_4) 0 128 = true := by decide +kernel

theorem s23_4_128 : G33.spanB (G33.checked g23_4 l23_4) 128 128 = true := by decide +kernel

theorem s23_4_256 : G33.spanB (G33.checked g23_4 l23_4) 256 128 = true := by decide +kernel

theorem s23_4_384 : G33.spanB (G33.checked g23_4 l23_4) 384 128 = true := by decide +kernel

theorem s23_4_512 : G33.spanB (G33.checked g23_4 l23_4) 512 128 = true := by decide +kernel

theorem s23_4_640 : G33.spanB (G33.checked g23_4 l23_4) 640 128 = true := by decide +kernel

theorem s23_4_768 : G33.spanB (G33.checked g23_4 l23_4) 768 128 = true := by decide +kernel

theorem s23_4_896 : G33.spanB (G33.checked g23_4 l23_4) 896 128 = true := by decide +kernel

theorem s23_4_1024 : G33.spanB (G33.checked g23_4 l23_4) 1024 128 = true := by decide +kernel

theorem s23_4_1152 : G33.spanB (G33.checked g23_4 l23_4) 1152 128 = true := by decide +kernel

theorem s23_4_1280 : G33.spanB (G33.checked g23_4 l23_4) 1280 128 = true := by decide +kernel

theorem s23_4_1408 : G33.spanB (G33.checked g23_4 l23_4) 1408 128 = true := by decide +kernel

theorem s23_4_1536 : G33.spanB (G33.checked g23_4 l23_4) 1536 128 = true := by decide +kernel

theorem e23_4 : ∀ j, j < 1664 → G33.checked g23_4 l23_4 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s23_4_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s23_4_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s23_4_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s23_4_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s23_4_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s23_4_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s23_4_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s23_4_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s23_4_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s23_4_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s23_4_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s23_4_1408 (by omega) (by omega)
  exact G33.readSpan s23_4_1536 (by omega) (by omega)

theorem shut23_4 : G33.Shut 11 (23, 4) :=
  G33.finish (G33.packCert g23_4 a23_4 e23_4) (by
    intro t ht
    simp [l23_4] at ht)

def g23_5 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 40139601664⟩,
  ⟨37, 31, 10, 71555327024⟩,
  ⟨61, 11, 9, 108475105466098852⟩,
  ⟨61, 50, 9, 1935033886583836892⟩,
  ⟨73, 27, 9, 609089407597419709724⟩,
  ⟨73, 46, 9, 667438373662504325570⟩,
  ⟨97, 22, 9, 91803207086048836858889118804⟩,
  ⟨97, 75, 9, 333780288764204729065763844⟩,
  ⟨109, 33, 8, 81545745394770704942985676412180⟩,
  ⟨109, 76, 8, 373959421163346260502149380177999⟩,
  ⟨157, 28, 8, 86353536751783019907322077148383065491361517616⟩,
  ⟨157, 129, 8, 53174822995961765272507214806307966231324477858⟩,
  ⟨181, 19, 8, 4499086151711960991283161666622328419803562803200⟩,
  ⟨181, 162, 8, 2698797794019514690363029343456484925206068493218089172⟩,
  ⟨193, 81, 8, 1572411075061236609929733384720221613354752440818861654627⟩,
  ⟨193, 112, 8, 10258011838641101270876565592996926824643557295053442002978⟩]

def l23_5 : List (Nat × Nat) := []

theorem a23_5 : (g23_5).all (G33.approved 23 5 11) = true := by decide +kernel

theorem s23_5_0 : G33.spanB (G33.checked g23_5 l23_5) 0 128 = true := by decide +kernel

theorem s23_5_128 : G33.spanB (G33.checked g23_5 l23_5) 128 128 = true := by decide +kernel

theorem s23_5_256 : G33.spanB (G33.checked g23_5 l23_5) 256 128 = true := by decide +kernel

theorem s23_5_384 : G33.spanB (G33.checked g23_5 l23_5) 384 128 = true := by decide +kernel

theorem s23_5_512 : G33.spanB (G33.checked g23_5 l23_5) 512 128 = true := by decide +kernel

theorem s23_5_640 : G33.spanB (G33.checked g23_5 l23_5) 640 128 = true := by decide +kernel

theorem s23_5_768 : G33.spanB (G33.checked g23_5 l23_5) 768 128 = true := by decide +kernel

theorem s23_5_896 : G33.spanB (G33.checked g23_5 l23_5) 896 128 = true := by decide +kernel

theorem s23_5_1024 : G33.spanB (G33.checked g23_5 l23_5) 1024 128 = true := by decide +kernel

theorem s23_5_1152 : G33.spanB (G33.checked g23_5 l23_5) 1152 128 = true := by decide +kernel

theorem s23_5_1280 : G33.spanB (G33.checked g23_5 l23_5) 1280 128 = true := by decide +kernel

theorem s23_5_1408 : G33.spanB (G33.checked g23_5 l23_5) 1408 128 = true := by decide +kernel

theorem s23_5_1536 : G33.spanB (G33.checked g23_5 l23_5) 1536 128 = true := by decide +kernel

theorem e23_5 : ∀ j, j < 1664 → G33.checked g23_5 l23_5 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s23_5_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s23_5_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s23_5_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s23_5_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s23_5_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s23_5_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s23_5_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s23_5_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s23_5_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s23_5_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s23_5_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s23_5_1408 (by omega) (by omega)
  exact G33.readSpan s23_5_1536 (by omega) (by omega)

theorem shut23_5 : G33.Shut 11 (23, 5) :=
  G33.finish (G33.packCert g23_5 a23_5 e23_5) (by
    intro t ht
    simp [l23_5] at ht)

end QEG
