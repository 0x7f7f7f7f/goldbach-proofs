import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 29+23i, 30+0i, 30+1i, 30+2i, 30+3i, 30+4i, 30+5i, 30+6i, 30+7i, 30+8i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g29_23 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 16743794376⟩,
  ⟨37, 31, 10, 112495597832⟩,
  ⟨61, 11, 9, 1276035479590248621⟩,
  ⟨61, 50, 9, 669374406688763217⟩,
  ⟨73, 27, 9, 5017531991240971229513⟩,
  ⟨73, 46, 9, 4792717408779564237459⟩,
  ⟨97, 22, 9, 45187490644878707223118759939⟩,
  ⟨97, 75, 9, 32090653283933203044476453891⟩,
  ⟨109, 33, 8, 387911963258610264923788470651458⟩,
  ⟨109, 76, 8, 578049364083911042617880516756371⟩,
  ⟨157, 28, 8, 40026373914453883264181223530767422951972779905⟩,
  ⟨157, 129, 8, 7144806690456148772326990073539263760498848264⟩,
  ⟨181, 19, 8, 1356310057699442766838507228322282509197662717093749854⟩,
  ⟨181, 162, 8, 3188564218646326806433703805402972849023969512523777⟩,
  ⟨193, 81, 8, 7998167007859370687102229280316804432344239692303847948420⟩,
  ⟨193, 112, 8, 3230704570291488601768335761619211888451203048303881093964⟩,
  ⟨229, 107, 7, 141856630134144950059222590245503233335581905972338548339575778019712⟩,
  ⟨229, 122, 7, 40523431803333461049242624077851919750590608854351814009257888073928⟩]

def l29_23 : List (Nat × Nat) := []

theorem a29_23 : (g29_23).all (G33.approved 29 23 11) = true := by decide +kernel

theorem s29_23_0 : G33.spanB (G33.checked g29_23 l29_23) 0 128 = true := by decide +kernel

theorem s29_23_128 : G33.spanB (G33.checked g29_23 l29_23) 128 128 = true := by decide +kernel

theorem s29_23_256 : G33.spanB (G33.checked g29_23 l29_23) 256 128 = true := by decide +kernel

theorem s29_23_384 : G33.spanB (G33.checked g29_23 l29_23) 384 128 = true := by decide +kernel

theorem s29_23_512 : G33.spanB (G33.checked g29_23 l29_23) 512 128 = true := by decide +kernel

theorem s29_23_640 : G33.spanB (G33.checked g29_23 l29_23) 640 128 = true := by decide +kernel

theorem s29_23_768 : G33.spanB (G33.checked g29_23 l29_23) 768 128 = true := by decide +kernel

theorem s29_23_896 : G33.spanB (G33.checked g29_23 l29_23) 896 128 = true := by decide +kernel

theorem s29_23_1024 : G33.spanB (G33.checked g29_23 l29_23) 1024 128 = true := by decide +kernel

theorem s29_23_1152 : G33.spanB (G33.checked g29_23 l29_23) 1152 128 = true := by decide +kernel

theorem s29_23_1280 : G33.spanB (G33.checked g29_23 l29_23) 1280 128 = true := by decide +kernel

theorem s29_23_1408 : G33.spanB (G33.checked g29_23 l29_23) 1408 128 = true := by decide +kernel

theorem s29_23_1536 : G33.spanB (G33.checked g29_23 l29_23) 1536 128 = true := by decide +kernel

theorem e29_23 : ∀ j, j < 1664 → G33.checked g29_23 l29_23 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s29_23_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s29_23_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s29_23_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s29_23_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s29_23_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s29_23_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s29_23_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s29_23_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s29_23_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s29_23_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s29_23_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s29_23_1408 (by omega) (by omega)
  exact G33.readSpan s29_23_1536 (by omega) (by omega)

theorem shut29_23 : G33.Shut 11 (29, 23) :=
  G33.finish (G33.packCert g29_23 a29_23 e29_23) (by
    intro t ht
    simp [l29_23] at ht)

def g30_0 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 71555327024⟩,
  ⟨37, 31, 10, 71555327024⟩,
  ⟨61, 11, 9, 432490754021135874⟩,
  ⟨61, 50, 9, 432490754021135874⟩,
  ⟨73, 27, 9, 2728316738730371187913⟩,
  ⟨73, 46, 9, 2728316738730371187913⟩,
  ⟨97, 22, 9, 19849721686398993864824550211⟩,
  ⟨97, 75, 9, 19849721686398993864824550211⟩,
  ⟨109, 33, 8, 206205250904079884900161323837448⟩,
  ⟨109, 76, 8, 206205250904079884900161323837448⟩,
  ⟨157, 28, 8, 18592810757260305444886592994398907786356660040⟩,
  ⟨157, 129, 8, 18592810757260305444886592994398907786356660040⟩,
  ⟨181, 19, 8, 918216956573984823522470680811252805908180459283616547⟩,
  ⟨181, 162, 8, 918216956573984823522470680811252805908180459283616547⟩,
  ⟨193, 81, 8, 883607526778122313092264319328957992630698328776717128344⟩,
  ⟨193, 112, 8, 883607526778122313092264319328957992630698328776717128344⟩,
  ⟨229, 107, 7, 3373272978952940332743572702110424233175703124039106509870687322185⟩]

def l30_0 : List (Nat × Nat) := []

theorem a30_0 : (g30_0).all (G33.approved 30 0 11) = true := by decide +kernel

theorem s30_0_0 : G33.spanB (G33.checked g30_0 l30_0) 0 128 = true := by decide +kernel

theorem s30_0_128 : G33.spanB (G33.checked g30_0 l30_0) 128 128 = true := by decide +kernel

theorem s30_0_256 : G33.spanB (G33.checked g30_0 l30_0) 256 128 = true := by decide +kernel

theorem s30_0_384 : G33.spanB (G33.checked g30_0 l30_0) 384 128 = true := by decide +kernel

theorem s30_0_512 : G33.spanB (G33.checked g30_0 l30_0) 512 128 = true := by decide +kernel

theorem s30_0_640 : G33.spanB (G33.checked g30_0 l30_0) 640 128 = true := by decide +kernel

theorem s30_0_768 : G33.spanB (G33.checked g30_0 l30_0) 768 128 = true := by decide +kernel

theorem s30_0_896 : G33.spanB (G33.checked g30_0 l30_0) 896 128 = true := by decide +kernel

theorem s30_0_1024 : G33.spanB (G33.checked g30_0 l30_0) 1024 128 = true := by decide +kernel

theorem s30_0_1152 : G33.spanB (G33.checked g30_0 l30_0) 1152 128 = true := by decide +kernel

theorem s30_0_1280 : G33.spanB (G33.checked g30_0 l30_0) 1280 128 = true := by decide +kernel

theorem s30_0_1408 : G33.spanB (G33.checked g30_0 l30_0) 1408 128 = true := by decide +kernel

theorem s30_0_1536 : G33.spanB (G33.checked g30_0 l30_0) 1536 128 = true := by decide +kernel

theorem e30_0 : ∀ j, j < 1664 → G33.checked g30_0 l30_0 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s30_0_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s30_0_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s30_0_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s30_0_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s30_0_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s30_0_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s30_0_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s30_0_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s30_0_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s30_0_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s30_0_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s30_0_1408 (by omega) (by omega)
  exact G33.readSpan s30_0_1536 (by omega) (by omega)

theorem shut30_0 : G33.Shut 11 (30, 0) :=
  G33.finish (G33.packCert g30_0 a30_0 e30_0) (by
    intro t ht
    simp [l30_0] at ht)

def g30_1 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 104258352273⟩,
  ⟨37, 31, 10, 96276644108⟩,
  ⟨61, 11, 9, 193080340280382629⟩,
  ⟨61, 50, 9, 373253923845827346⟩,
  ⟨73, 27, 9, 485785401994503840768⟩,
  ⟨73, 46, 9, 4209976859513008951333⟩,
  ⟨97, 22, 9, 93833281100068227480159357735⟩,
  ⟨97, 75, 9, 32090653283933203044476453891⟩,
  ⟨109, 33, 8, 506501370916866443328265730147665⟩,
  ⟨109, 76, 8, 7731163579137463670203572158854⟩,
  ⟨157, 28, 8, 21766796057116226870033928946267383021224100441⟩,
  ⟨157, 129, 8, 168599651255192377810703250106842277824866993305⟩,
  ⟨181, 19, 8, 320509511808989975121550915103258654443965393649938571⟩,
  ⟨181, 162, 8, 404044117441105159550142592658573946921276761942905456⟩,
  ⟨193, 81, 8, 9145951794389680257493343372751961705489520105501277328288⟩,
  ⟨193, 112, 8, 516630621819349264866632957128366949143866149329100624132⟩,
  ⟨229, 107, 7, 215689450809487007173148761984842101849970898017887396892627304528418⟩,
  ⟨229, 122, 7, 17205476697099854417294886084265030377448574087196699254099662237986⟩]

def l30_1 : List (Nat × Nat) := []

theorem a30_1 : (g30_1).all (G33.approved 30 1 11) = true := by decide +kernel

theorem s30_1_0 : G33.spanB (G33.checked g30_1 l30_1) 0 128 = true := by decide +kernel

theorem s30_1_128 : G33.spanB (G33.checked g30_1 l30_1) 128 128 = true := by decide +kernel

theorem s30_1_256 : G33.spanB (G33.checked g30_1 l30_1) 256 128 = true := by decide +kernel

theorem s30_1_384 : G33.spanB (G33.checked g30_1 l30_1) 384 128 = true := by decide +kernel

theorem s30_1_512 : G33.spanB (G33.checked g30_1 l30_1) 512 128 = true := by decide +kernel

theorem s30_1_640 : G33.spanB (G33.checked g30_1 l30_1) 640 128 = true := by decide +kernel

theorem s30_1_768 : G33.spanB (G33.checked g30_1 l30_1) 768 128 = true := by decide +kernel

theorem s30_1_896 : G33.spanB (G33.checked g30_1 l30_1) 896 128 = true := by decide +kernel

theorem s30_1_1024 : G33.spanB (G33.checked g30_1 l30_1) 1024 128 = true := by decide +kernel

theorem s30_1_1152 : G33.spanB (G33.checked g30_1 l30_1) 1152 128 = true := by decide +kernel

theorem s30_1_1280 : G33.spanB (G33.checked g30_1 l30_1) 1280 128 = true := by decide +kernel

theorem s30_1_1408 : G33.spanB (G33.checked g30_1 l30_1) 1408 128 = true := by decide +kernel

theorem s30_1_1536 : G33.spanB (G33.checked g30_1 l30_1) 1536 128 = true := by decide +kernel

theorem e30_1 : ∀ j, j < 1664 → G33.checked g30_1 l30_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s30_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s30_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s30_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s30_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s30_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s30_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s30_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s30_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s30_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s30_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s30_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s30_1_1408 (by omega) (by omega)
  exact G33.readSpan s30_1_1536 (by omega) (by omega)

theorem shut30_1 : G33.Shut 11 (30, 1) :=
  G33.finish (G33.packCert g30_1 a30_1 e30_1) (by
    intro t ht
    simp [l30_1] at ht)

def g30_2 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 29356015634⟩,
  ⟨37, 31, 10, 20804803056⟩,
  ⟨61, 11, 9, 1788329137264658925⟩,
  ⟨61, 50, 9, 892847448017338947⟩,
  ⟨73, 27, 9, 2595568738776138860936⟩,
  ⟨73, 46, 9, 1192342709014253619257⟩,
  ⟨97, 22, 9, 85622268134334961732016779416⟩,
  ⟨97, 75, 9, 41671175102827201287595016456⟩,
  ⟨109, 33, 8, 451284697686327999375553054408742⟩,
  ⟨109, 76, 8, 387026203330745492358455927798⟩,
  ⟨157, 28, 8, 14831407133415125868589184956769871822154898048⟩,
  ⟨157, 129, 8, 48348716319575886385916301087668516671618385784⟩,
  ⟨181, 19, 8, 2985581858027166127011863894755259566690784511467954779⟩,
  ⟨181, 162, 8, 1556443889799168400761379222518396904562137038983036931⟩,
  ⟨193, 81, 8, 6333426932836344403005790149735012575068016990735764489749⟩,
  ⟨193, 112, 8, 638498871393092776601832494085686576617623554818363854884⟩,
  ⟨229, 107, 7, 664165448846947337718026343516279272451482112021113025245018474750641⟩,
  ⟨229, 122, 7, 30599469811028655836307794559328263582692634557432629332577724950560⟩,
  ⟨241, 64, 7, 887698673506894491734879370519345654395823211440731780513313724401058090⟩]

def l30_2 : List (Nat × Nat) := []

theorem a30_2 : (g30_2).all (G33.approved 30 2 11) = true := by decide +kernel

theorem s30_2_0 : G33.spanB (G33.checked g30_2 l30_2) 0 128 = true := by decide +kernel

theorem s30_2_128 : G33.spanB (G33.checked g30_2 l30_2) 128 128 = true := by decide +kernel

theorem s30_2_256 : G33.spanB (G33.checked g30_2 l30_2) 256 128 = true := by decide +kernel

theorem s30_2_384 : G33.spanB (G33.checked g30_2 l30_2) 384 128 = true := by decide +kernel

theorem s30_2_512 : G33.spanB (G33.checked g30_2 l30_2) 512 128 = true := by decide +kernel

theorem s30_2_640 : G33.spanB (G33.checked g30_2 l30_2) 640 128 = true := by decide +kernel

theorem s30_2_768 : G33.spanB (G33.checked g30_2 l30_2) 768 128 = true := by decide +kernel

theorem s30_2_896 : G33.spanB (G33.checked g30_2 l30_2) 896 128 = true := by decide +kernel

theorem s30_2_1024 : G33.spanB (G33.checked g30_2 l30_2) 1024 128 = true := by decide +kernel

theorem s30_2_1152 : G33.spanB (G33.checked g30_2 l30_2) 1152 128 = true := by decide +kernel

theorem s30_2_1280 : G33.spanB (G33.checked g30_2 l30_2) 1280 128 = true := by decide +kernel

theorem s30_2_1408 : G33.spanB (G33.checked g30_2 l30_2) 1408 128 = true := by decide +kernel

theorem s30_2_1536 : G33.spanB (G33.checked g30_2 l30_2) 1536 128 = true := by decide +kernel

theorem e30_2 : ∀ j, j < 1664 → G33.checked g30_2 l30_2 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s30_2_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s30_2_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s30_2_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s30_2_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s30_2_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s30_2_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s30_2_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s30_2_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s30_2_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s30_2_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s30_2_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s30_2_1408 (by omega) (by omega)
  exact G33.readSpan s30_2_1536 (by omega) (by omega)

theorem shut30_2 : G33.Shut 11 (30, 2) :=
  G33.finish (G33.packCert g30_2 a30_2 e30_2) (by
    intro t ht
    simp [l30_2] at ht)

def g30_3 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 18260110379⟩,
  ⟨37, 31, 10, 86711124⟩,
  ⟨61, 11, 9, 324260702448782214⟩,
  ⟨61, 50, 9, 82190738863137793⟩,
  ⟨73, 27, 9, 6450925638230548794⟩,
  ⟨73, 46, 9, 8047464833799917815169⟩,
  ⟨97, 22, 9, 85041967743663665161590943933⟩,
  ⟨97, 75, 9, 52167569383636682353371124818⟩,
  ⟨109, 33, 8, 96351141808699941631406766622232⟩,
  ⟨109, 76, 8, 46220039428172553364249499969042⟩,
  ⟨157, 28, 8, 12889899778167960375314899983007821988957798920⟩,
  ⟨157, 129, 8, 171365647387128615516524860307622982867351198097⟩,
  ⟨181, 19, 8, 17401129489689240772309244911642636185262194739102272⟩,
  ⟨181, 162, 8, 160251159916463348385449022725281731833345705632204099⟩,
  ⟨193, 81, 8, 35999113512425496275379812610112742159802284917794567808⟩,
  ⟨193, 112, 8, 1595375759586535173803913716530733326916549334536721432773⟩]

def l30_3 : List (Nat × Nat) := []

theorem a30_3 : (g30_3).all (G33.approved 30 3 11) = true := by decide +kernel

theorem s30_3_0 : G33.spanB (G33.checked g30_3 l30_3) 0 128 = true := by decide +kernel

theorem s30_3_128 : G33.spanB (G33.checked g30_3 l30_3) 128 128 = true := by decide +kernel

theorem s30_3_256 : G33.spanB (G33.checked g30_3 l30_3) 256 128 = true := by decide +kernel

theorem s30_3_384 : G33.spanB (G33.checked g30_3 l30_3) 384 128 = true := by decide +kernel

theorem s30_3_512 : G33.spanB (G33.checked g30_3 l30_3) 512 128 = true := by decide +kernel

theorem s30_3_640 : G33.spanB (G33.checked g30_3 l30_3) 640 128 = true := by decide +kernel

theorem s30_3_768 : G33.spanB (G33.checked g30_3 l30_3) 768 128 = true := by decide +kernel

theorem s30_3_896 : G33.spanB (G33.checked g30_3 l30_3) 896 128 = true := by decide +kernel

theorem s30_3_1024 : G33.spanB (G33.checked g30_3 l30_3) 1024 128 = true := by decide +kernel

theorem s30_3_1152 : G33.spanB (G33.checked g30_3 l30_3) 1152 128 = true := by decide +kernel

theorem s30_3_1280 : G33.spanB (G33.checked g30_3 l30_3) 1280 128 = true := by decide +kernel

theorem s30_3_1408 : G33.spanB (G33.checked g30_3 l30_3) 1408 128 = true := by decide +kernel

theorem s30_3_1536 : G33.spanB (G33.checked g30_3 l30_3) 1536 128 = true := by decide +kernel

theorem e30_3 : ∀ j, j < 1664 → G33.checked g30_3 l30_3 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s30_3_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s30_3_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s30_3_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s30_3_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s30_3_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s30_3_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s30_3_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s30_3_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s30_3_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s30_3_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s30_3_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s30_3_1408 (by omega) (by omega)
  exact G33.readSpan s30_3_1536 (by omega) (by omega)

theorem shut30_3 : G33.Shut 11 (30, 3) :=
  G33.finish (G33.packCert g30_3 a30_3 e30_3) (by
    intro t ht
    simp [l30_3] at ht)

def g30_4 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 36777329870⟩,
  ⟨37, 31, 10, 40863007037⟩,
  ⟨61, 11, 9, 227401621985423408⟩,
  ⟨61, 50, 9, 229108037791757344⟩,
  ⟨73, 27, 9, 4792717408779564237459⟩,
  ⟨73, 46, 9, 8414237359592412046628⟩,
  ⟨97, 22, 9, 45058142330897661074510271752⟩,
  ⟨97, 75, 9, 80653543111842362554224910376⟩,
  ⟨109, 33, 8, 355160432422227890847272169507146⟩,
  ⟨109, 76, 8, 21234563475427803035440133499762⟩,
  ⟨157, 28, 8, 23137050940460325282018507298678830075119675592⟩,
  ⟨157, 129, 8, 52813857261836032503677703905384050680340676651⟩,
  ⟨181, 19, 8, 215645485649318485547193055318565085546480947496266890⟩,
  ⟨181, 162, 8, 3188564218646326806433703805402972849023969512523777⟩,
  ⟨193, 81, 8, 9656306152673759542483706051504056017605152948789871446480⟩,
  ⟨193, 112, 8, 6669732477125460657635336568179160969193887575923140611746⟩,
  ⟨229, 107, 7, 704901879667620483836445783156512780212628837697533957370548983146775⟩,
  ⟨229, 122, 7, 273635954532355648089272093681459069884666147462217535174097334735985⟩]

def l30_4 : List (Nat × Nat) := []

theorem a30_4 : (g30_4).all (G33.approved 30 4 11) = true := by decide +kernel

theorem s30_4_0 : G33.spanB (G33.checked g30_4 l30_4) 0 128 = true := by decide +kernel

theorem s30_4_128 : G33.spanB (G33.checked g30_4 l30_4) 128 128 = true := by decide +kernel

theorem s30_4_256 : G33.spanB (G33.checked g30_4 l30_4) 256 128 = true := by decide +kernel

theorem s30_4_384 : G33.spanB (G33.checked g30_4 l30_4) 384 128 = true := by decide +kernel

theorem s30_4_512 : G33.spanB (G33.checked g30_4 l30_4) 512 128 = true := by decide +kernel

theorem s30_4_640 : G33.spanB (G33.checked g30_4 l30_4) 640 128 = true := by decide +kernel

theorem s30_4_768 : G33.spanB (G33.checked g30_4 l30_4) 768 128 = true := by decide +kernel

theorem s30_4_896 : G33.spanB (G33.checked g30_4 l30_4) 896 128 = true := by decide +kernel

theorem s30_4_1024 : G33.spanB (G33.checked g30_4 l30_4) 1024 128 = true := by decide +kernel

theorem s30_4_1152 : G33.spanB (G33.checked g30_4 l30_4) 1152 128 = true := by decide +kernel

theorem s30_4_1280 : G33.spanB (G33.checked g30_4 l30_4) 1280 128 = true := by decide +kernel

theorem s30_4_1408 : G33.spanB (G33.checked g30_4 l30_4) 1408 128 = true := by decide +kernel

theorem s30_4_1536 : G33.spanB (G33.checked g30_4 l30_4) 1536 128 = true := by decide +kernel

theorem e30_4 : ∀ j, j < 1664 → G33.checked g30_4 l30_4 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s30_4_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s30_4_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s30_4_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s30_4_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s30_4_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s30_4_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s30_4_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s30_4_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s30_4_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s30_4_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s30_4_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s30_4_1408 (by omega) (by omega)
  exact G33.readSpan s30_4_1536 (by omega) (by omega)

theorem shut30_4 : G33.Shut 11 (30, 4) :=
  G33.finish (G33.packCert g30_4 a30_4 e30_4) (by
    intro t ht
    simp [l30_4] at ht)

def g30_5 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 1393975625⟩,
  ⟨37, 31, 10, 71613566275⟩,
  ⟨61, 11, 9, 1899391567901773945⟩,
  ⟨61, 50, 9, 563468302961936⟩,
  ⟨73, 27, 9, 537558683001046698596⟩,
  ⟨73, 46, 9, 8875507814470579791106⟩,
  ⟨97, 22, 9, 14856575004485752871897586482⟩,
  ⟨97, 75, 9, 41554334370764415599890547904⟩,
  ⟨109, 33, 8, 36603541804409774878313322961547⟩,
  ⟨109, 76, 8, 498361488248156074004048370613252⟩,
  ⟨157, 28, 8, 7144806690456148772326990073539263760498848264⟩,
  ⟨157, 129, 8, 9038510245344620851761653413970217874957164842⟩,
  ⟨181, 19, 8, 517441740328655042947042322005651923841394445006209745⟩,
  ⟨181, 162, 8, 1158795421068769613125223146287120717725217186778338480⟩,
  ⟨193, 81, 8, 1646373153187566586321279369289237720475051084777770722386⟩,
  ⟨193, 112, 8, 6770974384158542211375110861369720573971564269077258639507⟩,
  ⟨229, 107, 7, 603665562046586865287323198538104000606351178128883772502299194168747⟩,
  ⟨229, 122, 7, 14336153608325984597537103450524413296481797427723987070121943529654⟩,
  ⟨241, 64, 7, 28580309611848974196067848143171595711016782204537083237190603506116906⟩]

def l30_5 : List (Nat × Nat) := []

theorem a30_5 : (g30_5).all (G33.approved 30 5 11) = true := by decide +kernel

theorem s30_5_0 : G33.spanB (G33.checked g30_5 l30_5) 0 128 = true := by decide +kernel

theorem s30_5_128 : G33.spanB (G33.checked g30_5 l30_5) 128 128 = true := by decide +kernel

theorem s30_5_256 : G33.spanB (G33.checked g30_5 l30_5) 256 128 = true := by decide +kernel

theorem s30_5_384 : G33.spanB (G33.checked g30_5 l30_5) 384 128 = true := by decide +kernel

theorem s30_5_512 : G33.spanB (G33.checked g30_5 l30_5) 512 128 = true := by decide +kernel

theorem s30_5_640 : G33.spanB (G33.checked g30_5 l30_5) 640 128 = true := by decide +kernel

theorem s30_5_768 : G33.spanB (G33.checked g30_5 l30_5) 768 128 = true := by decide +kernel

theorem s30_5_896 : G33.spanB (G33.checked g30_5 l30_5) 896 128 = true := by decide +kernel

theorem s30_5_1024 : G33.spanB (G33.checked g30_5 l30_5) 1024 128 = true := by decide +kernel

theorem s30_5_1152 : G33.spanB (G33.checked g30_5 l30_5) 1152 128 = true := by decide +kernel

theorem s30_5_1280 : G33.spanB (G33.checked g30_5 l30_5) 1280 128 = true := by decide +kernel

theorem s30_5_1408 : G33.spanB (G33.checked g30_5 l30_5) 1408 128 = true := by decide +kernel

theorem s30_5_1536 : G33.spanB (G33.checked g30_5 l30_5) 1536 128 = true := by decide +kernel

theorem e30_5 : ∀ j, j < 1664 → G33.checked g30_5 l30_5 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s30_5_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s30_5_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s30_5_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s30_5_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s30_5_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s30_5_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s30_5_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s30_5_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s30_5_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s30_5_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s30_5_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s30_5_1408 (by omega) (by omega)
  exact G33.readSpan s30_5_1536 (by omega) (by omega)

theorem shut30_5 : G33.Shut 11 (30, 5) :=
  G33.finish (G33.packCert g30_5 a30_5 e30_5) (by
    intro t ht
    simp [l30_5] at ht)

def g30_6 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 10742514593⟩,
  ⟨37, 31, 10, 64961474661⟩,
  ⟨61, 11, 9, 2186671777297472330⟩,
  ⟨61, 50, 9, 156662828856512512⟩,
  ⟨73, 27, 9, 1337727298461317206153⟩,
  ⟨73, 46, 9, 7831382018530307214948⟩,
  ⟨97, 22, 9, 139041359011524716689617854580⟩,
  ⟨97, 75, 9, 108479940831253760641556534928⟩,
  ⟨109, 33, 8, 16610839447268358468131596624674⟩,
  ⟨109, 76, 8, 357485093366153538551667189002404⟩,
  ⟨157, 28, 8, 6035187755523084791321832058165895662304514521⟩,
  ⟨157, 129, 8, 2677516908446715109978901400375893145193358808⟩,
  ⟨181, 19, 8, 1007970256509080416093350642002680417676991436824602504⟩,
  ⟨181, 162, 8, 1700130745766782979827465693898665460963234609719689474⟩,
  ⟨193, 81, 8, 11184179023820482385353691666060568231328391688362501710984⟩,
  ⟨193, 112, 8, 10254050794492852096285122029005094490823465974429605765152⟩,
  ⟨229, 107, 7, 89428563998374195429185030529978068816601830263243925302772766953799⟩]

def l30_6 : List (Nat × Nat) := []

theorem a30_6 : (g30_6).all (G33.approved 30 6 11) = true := by decide +kernel

theorem s30_6_0 : G33.spanB (G33.checked g30_6 l30_6) 0 128 = true := by decide +kernel

theorem s30_6_128 : G33.spanB (G33.checked g30_6 l30_6) 128 128 = true := by decide +kernel

theorem s30_6_256 : G33.spanB (G33.checked g30_6 l30_6) 256 128 = true := by decide +kernel

theorem s30_6_384 : G33.spanB (G33.checked g30_6 l30_6) 384 128 = true := by decide +kernel

theorem s30_6_512 : G33.spanB (G33.checked g30_6 l30_6) 512 128 = true := by decide +kernel

theorem s30_6_640 : G33.spanB (G33.checked g30_6 l30_6) 640 128 = true := by decide +kernel

theorem s30_6_768 : G33.spanB (G33.checked g30_6 l30_6) 768 128 = true := by decide +kernel

theorem s30_6_896 : G33.spanB (G33.checked g30_6 l30_6) 896 128 = true := by decide +kernel

theorem s30_6_1024 : G33.spanB (G33.checked g30_6 l30_6) 1024 128 = true := by decide +kernel

theorem s30_6_1152 : G33.spanB (G33.checked g30_6 l30_6) 1152 128 = true := by decide +kernel

theorem s30_6_1280 : G33.spanB (G33.checked g30_6 l30_6) 1280 128 = true := by decide +kernel

theorem s30_6_1408 : G33.spanB (G33.checked g30_6 l30_6) 1408 128 = true := by decide +kernel

theorem s30_6_1536 : G33.spanB (G33.checked g30_6 l30_6) 1536 128 = true := by decide +kernel

theorem e30_6 : ∀ j, j < 1664 → G33.checked g30_6 l30_6 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s30_6_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s30_6_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s30_6_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s30_6_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s30_6_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s30_6_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s30_6_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s30_6_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s30_6_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s30_6_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s30_6_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s30_6_1408 (by omega) (by omega)
  exact G33.readSpan s30_6_1536 (by omega) (by omega)

theorem shut30_6 : G33.Shut 11 (30, 6) :=
  G33.finish (G33.packCert g30_6 a30_6 e30_6) (by
    intro t ht
    simp [l30_6] at ht)

def g30_7 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 17822688022⟩,
  ⟨37, 31, 10, 46006609920⟩,
  ⟨61, 11, 9, 1764877223814909272⟩,
  ⟨61, 50, 9, 75278037629529392⟩,
  ⟨73, 27, 9, 6041388139249378920331⟩,
  ⟨73, 46, 9, 2960003311336788919024⟩,
  ⟨97, 22, 9, 39840244833388869272299676160⟩,
  ⟨97, 75, 9, 13661774442040416696836605057⟩,
  ⟨109, 33, 8, 30518026716214544694303372058561⟩,
  ⟨109, 76, 8, 35835295885945669938381756179591⟩,
  ⟨157, 28, 8, 418149559493080136083926237945378691818199680⟩,
  ⟨157, 129, 8, 12335908458045321267815582980605774743510452242⟩,
  ⟨181, 19, 8, 670841626175555533562299014446590562446965996597289144⟩,
  ⟨181, 162, 8, 2601254186956860402887215017921013918381479510986104904⟩,
  ⟨193, 81, 8, 4128591626442738192085869227678310896527927667815927824844⟩,
  ⟨193, 112, 8, 1572411075061236609929733384720221613354752440818861654627⟩,
  ⟨229, 107, 7, 460755409478612523862005381462972738795355775919777998678228289847300⟩,
  ⟨229, 122, 7, 1007491637152092479233686984895699265356038786862221683178321621029⟩,
  ⟨241, 64, 7, 1830588348094399080631615725399289983572354858959466671016914873794224148⟩]

def l30_7 : List (Nat × Nat) := []

theorem a30_7 : (g30_7).all (G33.approved 30 7 11) = true := by decide +kernel

theorem s30_7_0 : G33.spanB (G33.checked g30_7 l30_7) 0 128 = true := by decide +kernel

theorem s30_7_128 : G33.spanB (G33.checked g30_7 l30_7) 128 128 = true := by decide +kernel

theorem s30_7_256 : G33.spanB (G33.checked g30_7 l30_7) 256 128 = true := by decide +kernel

theorem s30_7_384 : G33.spanB (G33.checked g30_7 l30_7) 384 128 = true := by decide +kernel

theorem s30_7_512 : G33.spanB (G33.checked g30_7 l30_7) 512 128 = true := by decide +kernel

theorem s30_7_640 : G33.spanB (G33.checked g30_7 l30_7) 640 128 = true := by decide +kernel

theorem s30_7_768 : G33.spanB (G33.checked g30_7 l30_7) 768 128 = true := by decide +kernel

theorem s30_7_896 : G33.spanB (G33.checked g30_7 l30_7) 896 128 = true := by decide +kernel

theorem s30_7_1024 : G33.spanB (G33.checked g30_7 l30_7) 1024 128 = true := by decide +kernel

theorem s30_7_1152 : G33.spanB (G33.checked g30_7 l30_7) 1152 128 = true := by decide +kernel

theorem s30_7_1280 : G33.spanB (G33.checked g30_7 l30_7) 1280 128 = true := by decide +kernel

theorem s30_7_1408 : G33.spanB (G33.checked g30_7 l30_7) 1408 128 = true := by decide +kernel

theorem s30_7_1536 : G33.spanB (G33.checked g30_7 l30_7) 1536 128 = true := by decide +kernel

theorem e30_7 : ∀ j, j < 1664 → G33.checked g30_7 l30_7 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s30_7_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s30_7_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s30_7_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s30_7_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s30_7_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s30_7_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s30_7_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s30_7_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s30_7_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s30_7_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s30_7_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s30_7_1408 (by omega) (by omega)
  exact G33.readSpan s30_7_1536 (by omega) (by omega)

theorem shut30_7 : G33.Shut 11 (30, 7) :=
  G33.finish (G33.packCert g30_7 a30_7 e30_7) (by
    intro t ht
    simp [l30_7] at ht)

def g30_8 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 6648789004⟩,
  ⟨37, 31, 10, 16743794376⟩,
  ⟨61, 11, 9, 703134456154546388⟩,
  ⟨61, 50, 9, 2657387869636897⟩,
  ⟨73, 27, 9, 1256724517122068481097⟩,
  ⟨73, 46, 9, 355268182360602264800⟩,
  ⟨97, 22, 9, 141787807687589006809764135553⟩,
  ⟨97, 75, 9, 90759506429972815969912382660⟩,
  ⟨109, 33, 8, 373959421163346260502149380177999⟩,
  ⟨109, 76, 8, 15312124179297113903858483540073⟩,
  ⟨157, 28, 8, 47546601979283158576221620361872195378455954166⟩,
  ⟨157, 129, 8, 23577898658192290303371751937575595535014934064⟩,
  ⟨181, 19, 8, 180536543744806519700983700520703367714032230401641415⟩,
  ⟨181, 162, 8, 96085346683763343331007303114815000419006472619820037⟩,
  ⟨193, 81, 8, 1594571924638045708417998247802623241389784435123497815265⟩,
  ⟨193, 112, 8, 279012972286883631094957169053542765567984353284623704645⟩,
  ⟨229, 107, 7, 121320190730632736800787421753180535741063649820924858348136094499073⟩,
  ⟨229, 122, 7, 493337086307718424152160507653063146912770798086608952696339937190370⟩,
  ⟨241, 64, 7, 891210329890804632095010289592139155104146488480630612204969174026555934⟩,
  ⟨241, 177, 7, 1946321737207254764528055544848668412748548498377177437333290288066724195⟩,
  ⟨277, 60, 7, 55284080708537308315990887316696907516359055632498504233635013040473049955117190096⟩]

def l30_8 : List (Nat × Nat) := []

theorem a30_8 : (g30_8).all (G33.approved 30 8 11) = true := by decide +kernel

theorem s30_8_0 : G33.spanB (G33.checked g30_8 l30_8) 0 128 = true := by decide +kernel

theorem s30_8_128 : G33.spanB (G33.checked g30_8 l30_8) 128 128 = true := by decide +kernel

theorem s30_8_256 : G33.spanB (G33.checked g30_8 l30_8) 256 128 = true := by decide +kernel

theorem s30_8_384 : G33.spanB (G33.checked g30_8 l30_8) 384 128 = true := by decide +kernel

theorem s30_8_512 : G33.spanB (G33.checked g30_8 l30_8) 512 128 = true := by decide +kernel

theorem s30_8_640 : G33.spanB (G33.checked g30_8 l30_8) 640 128 = true := by decide +kernel

theorem s30_8_768 : G33.spanB (G33.checked g30_8 l30_8) 768 128 = true := by decide +kernel

theorem s30_8_896 : G33.spanB (G33.checked g30_8 l30_8) 896 128 = true := by decide +kernel

theorem s30_8_1024 : G33.spanB (G33.checked g30_8 l30_8) 1024 128 = true := by decide +kernel

theorem s30_8_1152 : G33.spanB (G33.checked g30_8 l30_8) 1152 128 = true := by decide +kernel

theorem s30_8_1280 : G33.spanB (G33.checked g30_8 l30_8) 1280 128 = true := by decide +kernel

theorem s30_8_1408 : G33.spanB (G33.checked g30_8 l30_8) 1408 128 = true := by decide +kernel

theorem s30_8_1536 : G33.spanB (G33.checked g30_8 l30_8) 1536 128 = true := by decide +kernel

theorem e30_8 : ∀ j, j < 1664 → G33.checked g30_8 l30_8 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s30_8_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s30_8_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s30_8_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s30_8_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s30_8_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s30_8_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s30_8_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s30_8_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s30_8_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s30_8_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s30_8_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s30_8_1408 (by omega) (by omega)
  exact G33.readSpan s30_8_1536 (by omega) (by omega)

theorem shut30_8 : G33.Shut 11 (30, 8) :=
  G33.finish (G33.packCert g30_8 a30_8 e30_8) (by
    intro t ht
    simp [l30_8] at ht)

end QEG
