import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 23+16i, 23+17i, 23+18i, 23+19i, 23+20i, 23+21i, 23+22i, 23+23i, 24+0i, 24+1i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g23_16 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 6189514833⟩,
  ⟨37, 31, 10, 9848526983⟩,
  ⟨61, 11, 9, 289180989854859826⟩,
  ⟨61, 50, 9, 432490754021135874⟩,
  ⟨73, 27, 9, 60571629494693054529⟩,
  ⟨73, 46, 9, 3551635395061923993860⟩,
  ⟨97, 22, 9, 50143388594986066453230805764⟩,
  ⟨97, 75, 9, 61987166462953948351398789252⟩,
  ⟨109, 33, 8, 297267572869758349733689570311794⟩,
  ⟨109, 76, 8, 46220039428172553364249499969042⟩,
  ⟨157, 28, 8, 150588593749234706698728043656433775603576029591⟩,
  ⟨157, 129, 8, 84432191300529050790456142222058619865245346273⟩,
  ⟨181, 19, 8, 2503026347203611832617653667375370606087828681519344201⟩,
  ⟨181, 162, 8, 1797401528421415455153887561665167144537155215168659720⟩,
  ⟨193, 81, 8, 9656306152673759542483706051504056017605152948789871446480⟩,
  ⟨193, 112, 8, 6755507680737548435172380720181937781496237725448768869794⟩,
  ⟨229, 107, 7, 364518812626834538351031746011238274395608388799004516038860085817536⟩]

def l23_16 : List (Nat × Nat) := []

theorem a23_16 : (g23_16).all (G33.approved 23 16 11) = true := by decide +kernel

theorem s23_16_0 : G33.spanB (G33.checked g23_16 l23_16) 0 128 = true := by decide +kernel

theorem s23_16_128 : G33.spanB (G33.checked g23_16 l23_16) 128 128 = true := by decide +kernel

theorem s23_16_256 : G33.spanB (G33.checked g23_16 l23_16) 256 128 = true := by decide +kernel

theorem s23_16_384 : G33.spanB (G33.checked g23_16 l23_16) 384 128 = true := by decide +kernel

theorem s23_16_512 : G33.spanB (G33.checked g23_16 l23_16) 512 128 = true := by decide +kernel

theorem s23_16_640 : G33.spanB (G33.checked g23_16 l23_16) 640 128 = true := by decide +kernel

theorem s23_16_768 : G33.spanB (G33.checked g23_16 l23_16) 768 128 = true := by decide +kernel

theorem s23_16_896 : G33.spanB (G33.checked g23_16 l23_16) 896 128 = true := by decide +kernel

theorem s23_16_1024 : G33.spanB (G33.checked g23_16 l23_16) 1024 128 = true := by decide +kernel

theorem s23_16_1152 : G33.spanB (G33.checked g23_16 l23_16) 1152 128 = true := by decide +kernel

theorem s23_16_1280 : G33.spanB (G33.checked g23_16 l23_16) 1280 128 = true := by decide +kernel

theorem s23_16_1408 : G33.spanB (G33.checked g23_16 l23_16) 1408 128 = true := by decide +kernel

theorem s23_16_1536 : G33.spanB (G33.checked g23_16 l23_16) 1536 128 = true := by decide +kernel

theorem e23_16 : ∀ j, j < 1664 → G33.checked g23_16 l23_16 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s23_16_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s23_16_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s23_16_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s23_16_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s23_16_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s23_16_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s23_16_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s23_16_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s23_16_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s23_16_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s23_16_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s23_16_1408 (by omega) (by omega)
  exact G33.readSpan s23_16_1536 (by omega) (by omega)

theorem shut23_16 : G33.Shut 11 (23, 16) :=
  G33.finish (G33.packCert g23_16 a23_16 e23_16) (by
    intro t ht
    simp [l23_16] at ht)

def g23_17 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 19891106433⟩,
  ⟨37, 31, 10, 77319957208⟩,
  ⟨61, 11, 9, 1239618005210603529⟩,
  ⟨61, 50, 9, 373253923845827346⟩,
  ⟨73, 27, 9, 2405575522276334126092⟩,
  ⟨73, 46, 9, 376007390538536519682⟩,
  ⟨97, 22, 9, 56075434448839902036503301730⟩,
  ⟨97, 75, 9, 2482094992818802343865876802⟩,
  ⟨109, 33, 8, 170845938579744570213554092513964⟩,
  ⟨109, 76, 8, 21234563475427803035440133499762⟩,
  ⟨157, 28, 8, 171405937571804520844006007399288474281696502339⟩,
  ⟨157, 129, 8, 140058439947936422738521178468008900379749561344⟩,
  ⟨181, 19, 8, 1188939004195210274922554640054197216632584362630727766⟩,
  ⟨181, 162, 8, 246246025593207103913848564552318578873979138553772842⟩,
  ⟨193, 81, 8, 1646373153187566586321279369289237720475051084777770722386⟩,
  ⟨193, 112, 8, 490487631144667847592451894111971483351017808234601203145⟩,
  ⟨229, 107, 7, 107950189744312060662343189882741716384204682412106410781850646168402⟩,
  ⟨229, 122, 7, 824810223309576840576628539373418626642606209277037264224276334102634⟩]

def l23_17 : List (Nat × Nat) := []

theorem a23_17 : (g23_17).all (G33.approved 23 17 11) = true := by decide +kernel

theorem s23_17_0 : G33.spanB (G33.checked g23_17 l23_17) 0 128 = true := by decide +kernel

theorem s23_17_128 : G33.spanB (G33.checked g23_17 l23_17) 128 128 = true := by decide +kernel

theorem s23_17_256 : G33.spanB (G33.checked g23_17 l23_17) 256 128 = true := by decide +kernel

theorem s23_17_384 : G33.spanB (G33.checked g23_17 l23_17) 384 128 = true := by decide +kernel

theorem s23_17_512 : G33.spanB (G33.checked g23_17 l23_17) 512 128 = true := by decide +kernel

theorem s23_17_640 : G33.spanB (G33.checked g23_17 l23_17) 640 128 = true := by decide +kernel

theorem s23_17_768 : G33.spanB (G33.checked g23_17 l23_17) 768 128 = true := by decide +kernel

theorem s23_17_896 : G33.spanB (G33.checked g23_17 l23_17) 896 128 = true := by decide +kernel

theorem s23_17_1024 : G33.spanB (G33.checked g23_17 l23_17) 1024 128 = true := by decide +kernel

theorem s23_17_1152 : G33.spanB (G33.checked g23_17 l23_17) 1152 128 = true := by decide +kernel

theorem s23_17_1280 : G33.spanB (G33.checked g23_17 l23_17) 1280 128 = true := by decide +kernel

theorem s23_17_1408 : G33.spanB (G33.checked g23_17 l23_17) 1408 128 = true := by decide +kernel

theorem s23_17_1536 : G33.spanB (G33.checked g23_17 l23_17) 1536 128 = true := by decide +kernel

theorem e23_17 : ∀ j, j < 1664 → G33.checked g23_17 l23_17 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s23_17_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s23_17_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s23_17_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s23_17_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s23_17_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s23_17_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s23_17_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s23_17_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s23_17_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s23_17_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s23_17_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s23_17_1408 (by omega) (by omega)
  exact G33.readSpan s23_17_1536 (by omega) (by omega)

theorem shut23_17 : G33.Shut 11 (23, 17) :=
  G33.finish (G33.packCert g23_17 a23_17 e23_17) (by
    intro t ht
    simp [l23_17] at ht)

def g23_18 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 123621212740⟩,
  ⟨37, 31, 10, 90415661193⟩,
  ⟨61, 11, 9, 1276035479590248621⟩,
  ⟨61, 50, 9, 892847448017338947⟩,
  ⟨73, 27, 9, 4727213260444483524768⟩,
  ⟨73, 46, 9, 643240874749110788352⟩,
  ⟨97, 22, 9, 50238520734370324090439862790⟩,
  ⟨97, 75, 9, 107866702104070013240786084138⟩,
  ⟨109, 33, 8, 179145523669573597535401557533704⟩,
  ⟨109, 76, 8, 498361488248156074004048370613252⟩,
  ⟨157, 28, 8, 51382327640960987214045143356923483062908758537⟩,
  ⟨157, 129, 8, 48978600160710572202871745935884836333014025288⟩,
  ⟨181, 19, 8, 1775693846708009850335206940223356619543133887476261768⟩,
  ⟨181, 162, 8, 2318270811853987115747444463242098646214987756261610564⟩,
  ⟨193, 81, 8, 11184179023820482385353691666060568231328391688362501710984⟩,
  ⟨193, 112, 8, 3604431055693074207269334129938356347931145637975088833224⟩,
  ⟨229, 107, 7, 26966739421092030974568226760974708664795440832199238057502527457308⟩]

def l23_18 : List (Nat × Nat) := []

theorem a23_18 : (g23_18).all (G33.approved 23 18 11) = true := by decide +kernel

theorem s23_18_0 : G33.spanB (G33.checked g23_18 l23_18) 0 128 = true := by decide +kernel

theorem s23_18_128 : G33.spanB (G33.checked g23_18 l23_18) 128 128 = true := by decide +kernel

theorem s23_18_256 : G33.spanB (G33.checked g23_18 l23_18) 256 128 = true := by decide +kernel

theorem s23_18_384 : G33.spanB (G33.checked g23_18 l23_18) 384 128 = true := by decide +kernel

theorem s23_18_512 : G33.spanB (G33.checked g23_18 l23_18) 512 128 = true := by decide +kernel

theorem s23_18_640 : G33.spanB (G33.checked g23_18 l23_18) 640 128 = true := by decide +kernel

theorem s23_18_768 : G33.spanB (G33.checked g23_18 l23_18) 768 128 = true := by decide +kernel

theorem s23_18_896 : G33.spanB (G33.checked g23_18 l23_18) 896 128 = true := by decide +kernel

theorem s23_18_1024 : G33.spanB (G33.checked g23_18 l23_18) 1024 128 = true := by decide +kernel

theorem s23_18_1152 : G33.spanB (G33.checked g23_18 l23_18) 1152 128 = true := by decide +kernel

theorem s23_18_1280 : G33.spanB (G33.checked g23_18 l23_18) 1280 128 = true := by decide +kernel

theorem s23_18_1408 : G33.spanB (G33.checked g23_18 l23_18) 1408 128 = true := by decide +kernel

theorem s23_18_1536 : G33.spanB (G33.checked g23_18 l23_18) 1536 128 = true := by decide +kernel

theorem e23_18 : ∀ j, j < 1664 → G33.checked g23_18 l23_18 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s23_18_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s23_18_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s23_18_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s23_18_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s23_18_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s23_18_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s23_18_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s23_18_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s23_18_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s23_18_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s23_18_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s23_18_1408 (by omega) (by omega)
  exact G33.readSpan s23_18_1536 (by omega) (by omega)

theorem shut23_18 : G33.Shut 11 (23, 18) :=
  G33.finish (G33.packCert g23_18 a23_18 e23_18) (by
    intro t ht
    simp [l23_18] at ht)

def g23_19 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 90415661193⟩,
  ⟨37, 31, 10, 123621212740⟩,
  ⟨61, 11, 9, 216317917686509568⟩,
  ⟨61, 50, 9, 82190738863137793⟩,
  ⟨73, 27, 9, 38066720688013438224⟩,
  ⟨73, 46, 9, 1560408641527979714227⟩,
  ⟨97, 22, 9, 27971407857486238550571828394⟩,
  ⟨97, 75, 9, 115219480978931831999397234234⟩,
  ⟨109, 33, 8, 406561044132988341075257007825429⟩,
  ⟨109, 76, 8, 357485093366153538551667189002404⟩,
  ⟨157, 28, 8, 104708401716193878040304185780138787284675205866⟩,
  ⟨157, 129, 8, 114363099789032209097706909210143519880860738646⟩,
  ⟨181, 19, 8, 551326812763817752401778793027630919338410323520537873⟩,
  ⟨181, 162, 8, 289612817228668217978422486522393428274382363141940874⟩,
  ⟨193, 81, 8, 4128591626442738192085869227678310896527927667815927824844⟩,
  ⟨193, 112, 8, 6696485368473851703868100613309855019953996879962780049600⟩]

def l23_19 : List (Nat × Nat) := []

theorem a23_19 : (g23_19).all (G33.approved 23 19 11) = true := by decide +kernel

theorem s23_19_0 : G33.spanB (G33.checked g23_19 l23_19) 0 128 = true := by decide +kernel

theorem s23_19_128 : G33.spanB (G33.checked g23_19 l23_19) 128 128 = true := by decide +kernel

theorem s23_19_256 : G33.spanB (G33.checked g23_19 l23_19) 256 128 = true := by decide +kernel

theorem s23_19_384 : G33.spanB (G33.checked g23_19 l23_19) 384 128 = true := by decide +kernel

theorem s23_19_512 : G33.spanB (G33.checked g23_19 l23_19) 512 128 = true := by decide +kernel

theorem s23_19_640 : G33.spanB (G33.checked g23_19 l23_19) 640 128 = true := by decide +kernel

theorem s23_19_768 : G33.spanB (G33.checked g23_19 l23_19) 768 128 = true := by decide +kernel

theorem s23_19_896 : G33.spanB (G33.checked g23_19 l23_19) 896 128 = true := by decide +kernel

theorem s23_19_1024 : G33.spanB (G33.checked g23_19 l23_19) 1024 128 = true := by decide +kernel

theorem s23_19_1152 : G33.spanB (G33.checked g23_19 l23_19) 1152 128 = true := by decide +kernel

theorem s23_19_1280 : G33.spanB (G33.checked g23_19 l23_19) 1280 128 = true := by decide +kernel

theorem s23_19_1408 : G33.spanB (G33.checked g23_19 l23_19) 1408 128 = true := by decide +kernel

theorem s23_19_1536 : G33.spanB (G33.checked g23_19 l23_19) 1536 128 = true := by decide +kernel

theorem e23_19 : ∀ j, j < 1664 → G33.checked g23_19 l23_19 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s23_19_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s23_19_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s23_19_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s23_19_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s23_19_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s23_19_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s23_19_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s23_19_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s23_19_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s23_19_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s23_19_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s23_19_1408 (by omega) (by omega)
  exact G33.readSpan s23_19_1536 (by omega) (by omega)

theorem shut23_19 : G33.Shut 11 (23, 19) :=
  G33.finish (G33.packCert g23_19 a23_19 e23_19) (by
    intro t ht
    simp [l23_19] at ht)

def g23_20 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 77319957208⟩,
  ⟨37, 31, 10, 19891106433⟩,
  ⟨61, 11, 9, 1195726597358092429⟩,
  ⟨61, 50, 9, 229108037791757344⟩,
  ⟨73, 27, 9, 5710465953238689752233⟩,
  ⟨73, 46, 9, 5018602448409779529758⟩,
  ⟨97, 22, 9, 32211455536192159187886633⟩,
  ⟨97, 75, 9, 2561500789462583126999014944⟩,
  ⟨109, 33, 8, 630657412181985197278546755240300⟩,
  ⟨109, 76, 8, 35835295885945669938381756179591⟩,
  ⟨157, 28, 8, 2751968654190298058956723124620264363826532409⟩,
  ⟨157, 129, 8, 2857656105944822636613012456492066598721195426⟩,
  ⟨181, 19, 8, 1680670313279076411459997071601791683145914818706426146⟩,
  ⟨181, 162, 8, 48662501067352160436090355212018296692052883270864641⟩,
  ⟨193, 81, 8, 1594571924638045708417998247802623241389784435123497815265⟩,
  ⟨193, 112, 8, 7949294010574167536357582301273723965318008118465440552760⟩,
  ⟨229, 107, 7, 33129181346612392501439527354570209969262793133500370702772063602962⟩]

def l23_20 : List (Nat × Nat) := []

theorem a23_20 : (g23_20).all (G33.approved 23 20 11) = true := by decide +kernel

theorem s23_20_0 : G33.spanB (G33.checked g23_20 l23_20) 0 128 = true := by decide +kernel

theorem s23_20_128 : G33.spanB (G33.checked g23_20 l23_20) 128 128 = true := by decide +kernel

theorem s23_20_256 : G33.spanB (G33.checked g23_20 l23_20) 256 128 = true := by decide +kernel

theorem s23_20_384 : G33.spanB (G33.checked g23_20 l23_20) 384 128 = true := by decide +kernel

theorem s23_20_512 : G33.spanB (G33.checked g23_20 l23_20) 512 128 = true := by decide +kernel

theorem s23_20_640 : G33.spanB (G33.checked g23_20 l23_20) 640 128 = true := by decide +kernel

theorem s23_20_768 : G33.spanB (G33.checked g23_20 l23_20) 768 128 = true := by decide +kernel

theorem s23_20_896 : G33.spanB (G33.checked g23_20 l23_20) 896 128 = true := by decide +kernel

theorem s23_20_1024 : G33.spanB (G33.checked g23_20 l23_20) 1024 128 = true := by decide +kernel

theorem s23_20_1152 : G33.spanB (G33.checked g23_20 l23_20) 1152 128 = true := by decide +kernel

theorem s23_20_1280 : G33.spanB (G33.checked g23_20 l23_20) 1280 128 = true := by decide +kernel

theorem s23_20_1408 : G33.spanB (G33.checked g23_20 l23_20) 1408 128 = true := by decide +kernel

theorem s23_20_1536 : G33.spanB (G33.checked g23_20 l23_20) 1536 128 = true := by decide +kernel

theorem e23_20 : ∀ j, j < 1664 → G33.checked g23_20 l23_20 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s23_20_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s23_20_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s23_20_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s23_20_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s23_20_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s23_20_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s23_20_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s23_20_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s23_20_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s23_20_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s23_20_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s23_20_1408 (by omega) (by omega)
  exact G33.readSpan s23_20_1536 (by omega) (by omega)

theorem shut23_20 : G33.Shut 11 (23, 20) :=
  G33.finish (G33.packCert g23_20 a23_20 e23_20) (by
    intro t ht
    simp [l23_20] at ht)

def g23_21 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 9848526983⟩,
  ⟨37, 31, 10, 6189514833⟩,
  ⟨61, 11, 9, 594483983952249920⟩,
  ⟨61, 50, 9, 563468302961936⟩,
  ⟨73, 27, 9, 8860788656999711883298⟩,
  ⟨73, 46, 9, 526495861070182812448⟩,
  ⟨97, 22, 9, 79886915695334382210901610755⟩,
  ⟨97, 75, 9, 60780976050897307662650967095⟩,
  ⟨109, 33, 8, 1592051782192587488153697042544⟩,
  ⟨109, 76, 8, 15312124179297113903858483540073⟩,
  ⟨157, 28, 8, 115646868404830872983448166084778389853463511178⟩,
  ⟨157, 129, 8, 1439584970372340697326680165250308280678257546⟩,
  ⟨181, 19, 8, 1943815449202443791439829315764316838833342713766809136⟩,
  ⟨181, 162, 8, 12092844741756913115213456356567457679268430352534754⟩,
  ⟨193, 81, 8, 541798284057908554117654925710669428966020250357580906599⟩,
  ⟨193, 112, 8, 11189748600263523873091570292330454651697919943566253494280⟩,
  ⟨229, 107, 7, 488215922731276771341633076130638424255771198306395661593331208198⟩]

def l23_21 : List (Nat × Nat) := []

theorem a23_21 : (g23_21).all (G33.approved 23 21 11) = true := by decide +kernel

theorem s23_21_0 : G33.spanB (G33.checked g23_21 l23_21) 0 128 = true := by decide +kernel

theorem s23_21_128 : G33.spanB (G33.checked g23_21 l23_21) 128 128 = true := by decide +kernel

theorem s23_21_256 : G33.spanB (G33.checked g23_21 l23_21) 256 128 = true := by decide +kernel

theorem s23_21_384 : G33.spanB (G33.checked g23_21 l23_21) 384 128 = true := by decide +kernel

theorem s23_21_512 : G33.spanB (G33.checked g23_21 l23_21) 512 128 = true := by decide +kernel

theorem s23_21_640 : G33.spanB (G33.checked g23_21 l23_21) 640 128 = true := by decide +kernel

theorem s23_21_768 : G33.spanB (G33.checked g23_21 l23_21) 768 128 = true := by decide +kernel

theorem s23_21_896 : G33.spanB (G33.checked g23_21 l23_21) 896 128 = true := by decide +kernel

theorem s23_21_1024 : G33.spanB (G33.checked g23_21 l23_21) 1024 128 = true := by decide +kernel

theorem s23_21_1152 : G33.spanB (G33.checked g23_21 l23_21) 1152 128 = true := by decide +kernel

theorem s23_21_1280 : G33.spanB (G33.checked g23_21 l23_21) 1280 128 = true := by decide +kernel

theorem s23_21_1408 : G33.spanB (G33.checked g23_21 l23_21) 1408 128 = true := by decide +kernel

theorem s23_21_1536 : G33.spanB (G33.checked g23_21 l23_21) 1536 128 = true := by decide +kernel

theorem e23_21 : ∀ j, j < 1664 → G33.checked g23_21 l23_21 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s23_21_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s23_21_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s23_21_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s23_21_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s23_21_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s23_21_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s23_21_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s23_21_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s23_21_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s23_21_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s23_21_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s23_21_1408 (by omega) (by omega)
  exact G33.readSpan s23_21_1536 (by omega) (by omega)

theorem shut23_21 : G33.Shut 11 (23, 21) :=
  G33.finish (G33.packCert g23_21 a23_21 e23_21) (by
    intro t ht
    simp [l23_21] at ht)

def g23_22 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 13043770690⟩,
  ⟨37, 31, 10, 112495597832⟩,
  ⟨61, 11, 9, 1790210581310342348⟩,
  ⟨61, 50, 9, 156662828856512512⟩,
  ⟨73, 27, 9, 355268182360602264800⟩,
  ⟨73, 46, 9, 1125416351094983473172⟩,
  ⟨97, 22, 9, 25099004005659299691764211713⟩,
  ⟨97, 75, 9, 4048090183411913345354361820⟩,
  ⟨109, 33, 8, 332293011063157393407025756703258⟩,
  ⟨109, 76, 8, 123499867617806487766967459545154⟩,
  ⟨157, 28, 8, 12178625989780362815100609275566819750548549664⟩,
  ⟨157, 129, 8, 34361209341847682697703571090245265348172481838⟩,
  ⟨181, 19, 8, 59866189920104150122531924414235871518728745258090816⟩,
  ⟨181, 162, 8, 682916611129769319596486826499229154234765346908709082⟩,
  ⟨193, 81, 8, 2520578293332768275256483617771377409939372339336064282925⟩,
  ⟨193, 112, 8, 8082002886470803547121043621421860540645525651833672712224⟩,
  ⟨229, 107, 7, 40523431803333461049242624077851919750590608854351814009257888073928⟩,
  ⟨229, 122, 7, 326284650729678827510401267122899707648255402938693562718097642375808⟩]

def l23_22 : List (Nat × Nat) := []

theorem a23_22 : (g23_22).all (G33.approved 23 22 11) = true := by decide +kernel

theorem s23_22_0 : G33.spanB (G33.checked g23_22 l23_22) 0 128 = true := by decide +kernel

theorem s23_22_128 : G33.spanB (G33.checked g23_22 l23_22) 128 128 = true := by decide +kernel

theorem s23_22_256 : G33.spanB (G33.checked g23_22 l23_22) 256 128 = true := by decide +kernel

theorem s23_22_384 : G33.spanB (G33.checked g23_22 l23_22) 384 128 = true := by decide +kernel

theorem s23_22_512 : G33.spanB (G33.checked g23_22 l23_22) 512 128 = true := by decide +kernel

theorem s23_22_640 : G33.spanB (G33.checked g23_22 l23_22) 640 128 = true := by decide +kernel

theorem s23_22_768 : G33.spanB (G33.checked g23_22 l23_22) 768 128 = true := by decide +kernel

theorem s23_22_896 : G33.spanB (G33.checked g23_22 l23_22) 896 128 = true := by decide +kernel

theorem s23_22_1024 : G33.spanB (G33.checked g23_22 l23_22) 1024 128 = true := by decide +kernel

theorem s23_22_1152 : G33.spanB (G33.checked g23_22 l23_22) 1152 128 = true := by decide +kernel

theorem s23_22_1280 : G33.spanB (G33.checked g23_22 l23_22) 1280 128 = true := by decide +kernel

theorem s23_22_1408 : G33.spanB (G33.checked g23_22 l23_22) 1408 128 = true := by decide +kernel

theorem s23_22_1536 : G33.spanB (G33.checked g23_22 l23_22) 1536 128 = true := by decide +kernel

theorem e23_22 : ∀ j, j < 1664 → G33.checked g23_22 l23_22 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s23_22_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s23_22_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s23_22_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s23_22_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s23_22_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s23_22_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s23_22_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s23_22_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s23_22_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s23_22_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s23_22_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s23_22_1408 (by omega) (by omega)
  exact G33.readSpan s23_22_1536 (by omega) (by omega)

theorem shut23_22 : G33.Shut 11 (23, 22) :=
  G33.finish (G33.packCert g23_22 a23_22 e23_22) (by
    intro t ht
    simp [l23_22] at ht)

def g23_23 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 52078859674⟩,
  ⟨37, 31, 10, 51666259040⟩,
  ⟨61, 11, 9, 1063567616133453526⟩,
  ⟨61, 50, 9, 75278037629529392⟩,
  ⟨73, 27, 9, 2960003311336788919024⟩,
  ⟨73, 46, 9, 2836197050213879858262⟩,
  ⟨97, 22, 9, 105393097838348297599987620200⟩,
  ⟨97, 75, 9, 81817274408584801207200017408⟩,
  ⟨109, 33, 8, 548204495640257580901981669031973⟩,
  ⟨109, 76, 8, 490633186908719840535977849264373⟩,
  ⟨157, 28, 8, 20895802516615146698940338125480190613437690565⟩,
  ⟨157, 129, 8, 11685957994303785874230848384937286891078356001⟩,
  ⟨181, 19, 8, 105649222152823322423134361332733266676342294166049410⟩,
  ⟨181, 162, 8, 2895015815181179545172378364644196132035365170318341208⟩,
  ⟨193, 81, 8, 846477127991241972492447079224448819082793573590184935924⟩,
  ⟨193, 112, 8, 59052954849275801756840971563748900797098919514243400474⟩,
  ⟨229, 107, 7, 270665779423560134371817539008124707291617545105488275684043621736578⟩,
  ⟨229, 122, 7, 35437843692042776627825716739213816131086001157692480889400163993394⟩,
  ⟨241, 64, 7, 667585991501517652399785521984893721663730917908298575146155591435584010⟩]

def l23_23 : List (Nat × Nat) := []

theorem a23_23 : (g23_23).all (G33.approved 23 23 11) = true := by decide +kernel

theorem s23_23_0 : G33.spanB (G33.checked g23_23 l23_23) 0 128 = true := by decide +kernel

theorem s23_23_128 : G33.spanB (G33.checked g23_23 l23_23) 128 128 = true := by decide +kernel

theorem s23_23_256 : G33.spanB (G33.checked g23_23 l23_23) 256 128 = true := by decide +kernel

theorem s23_23_384 : G33.spanB (G33.checked g23_23 l23_23) 384 128 = true := by decide +kernel

theorem s23_23_512 : G33.spanB (G33.checked g23_23 l23_23) 512 128 = true := by decide +kernel

theorem s23_23_640 : G33.spanB (G33.checked g23_23 l23_23) 640 128 = true := by decide +kernel

theorem s23_23_768 : G33.spanB (G33.checked g23_23 l23_23) 768 128 = true := by decide +kernel

theorem s23_23_896 : G33.spanB (G33.checked g23_23 l23_23) 896 128 = true := by decide +kernel

theorem s23_23_1024 : G33.spanB (G33.checked g23_23 l23_23) 1024 128 = true := by decide +kernel

theorem s23_23_1152 : G33.spanB (G33.checked g23_23 l23_23) 1152 128 = true := by decide +kernel

theorem s23_23_1280 : G33.spanB (G33.checked g23_23 l23_23) 1280 128 = true := by decide +kernel

theorem s23_23_1408 : G33.spanB (G33.checked g23_23 l23_23) 1408 128 = true := by decide +kernel

theorem s23_23_1536 : G33.spanB (G33.checked g23_23 l23_23) 1536 128 = true := by decide +kernel

theorem e23_23 : ∀ j, j < 1664 → G33.checked g23_23 l23_23 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s23_23_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s23_23_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s23_23_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s23_23_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s23_23_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s23_23_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s23_23_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s23_23_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s23_23_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s23_23_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s23_23_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s23_23_1408 (by omega) (by omega)
  exact G33.readSpan s23_23_1536 (by omega) (by omega)

theorem shut23_23 : G33.Shut 11 (23, 23) :=
  G33.finish (G33.packCert g23_23 a23_23 e23_23) (by
    intro t ht
    simp [l23_23] at ht)

def g24_0 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 96276644108⟩,
  ⟨37, 31, 10, 96276644108⟩,
  ⟨61, 11, 9, 1899391567901773945⟩,
  ⟨61, 50, 9, 1899391567901773945⟩,
  ⟨73, 27, 9, 2071387388616267469833⟩,
  ⟨73, 46, 9, 2071387388616267469833⟩,
  ⟨97, 22, 9, 4048090183411913345354361820⟩,
  ⟨97, 75, 9, 4048090183411913345354361820⟩,
  ⟨109, 33, 8, 83051777655338168035330327123236⟩,
  ⟨109, 76, 8, 83051777655338168035330327123236⟩,
  ⟨157, 28, 8, 139912662195107962910052855300657285858180544402⟩,
  ⟨157, 129, 8, 139912662195107962910052855300657285858180544402⟩,
  ⟨181, 19, 8, 289612817228668217978422486522393428274382363141940874⟩,
  ⟨181, 162, 8, 289612817228668217978422486522393428274382363141940874⟩,
  ⟨193, 81, 8, 1770640437874449466716920389635380870278100174460868896519⟩,
  ⟨193, 112, 8, 1770640437874449466716920389635380870278100174460868896519⟩,
  ⟨229, 107, 7, 321419607824405681685022321680778242947504148496329545114603555853608⟩,
  ⟨229, 122, 7, 321419607824405681685022321680778242947504148496329545114603555853608⟩,
  ⟨241, 64, 7, 124359711216292055580498333461685616374591692400990559146238839939437068⟩,
  ⟨241, 177, 7, 124359711216292055580498333461685616374591692400990559146238839939437068⟩,
  ⟨277, 60, 7, 198258882631858721594228248575161848919516206147759564509575254597813549233488531546⟩]

def l24_0 : List (Nat × Nat) := []

theorem a24_0 : (g24_0).all (G33.approved 24 0 11) = true := by decide +kernel

theorem s24_0_0 : G33.spanB (G33.checked g24_0 l24_0) 0 128 = true := by decide +kernel

theorem s24_0_128 : G33.spanB (G33.checked g24_0 l24_0) 128 128 = true := by decide +kernel

theorem s24_0_256 : G33.spanB (G33.checked g24_0 l24_0) 256 128 = true := by decide +kernel

theorem s24_0_384 : G33.spanB (G33.checked g24_0 l24_0) 384 128 = true := by decide +kernel

theorem s24_0_512 : G33.spanB (G33.checked g24_0 l24_0) 512 128 = true := by decide +kernel

theorem s24_0_640 : G33.spanB (G33.checked g24_0 l24_0) 640 128 = true := by decide +kernel

theorem s24_0_768 : G33.spanB (G33.checked g24_0 l24_0) 768 128 = true := by decide +kernel

theorem s24_0_896 : G33.spanB (G33.checked g24_0 l24_0) 896 128 = true := by decide +kernel

theorem s24_0_1024 : G33.spanB (G33.checked g24_0 l24_0) 1024 128 = true := by decide +kernel

theorem s24_0_1152 : G33.spanB (G33.checked g24_0 l24_0) 1152 128 = true := by decide +kernel

theorem s24_0_1280 : G33.spanB (G33.checked g24_0 l24_0) 1280 128 = true := by decide +kernel

theorem s24_0_1408 : G33.spanB (G33.checked g24_0 l24_0) 1408 128 = true := by decide +kernel

theorem s24_0_1536 : G33.spanB (G33.checked g24_0 l24_0) 1536 128 = true := by decide +kernel

theorem e24_0 : ∀ j, j < 1664 → G33.checked g24_0 l24_0 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s24_0_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s24_0_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s24_0_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s24_0_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s24_0_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s24_0_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s24_0_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s24_0_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s24_0_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s24_0_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s24_0_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s24_0_1408 (by omega) (by omega)
  exact G33.readSpan s24_0_1536 (by omega) (by omega)

theorem shut24_0 : G33.Shut 11 (24, 0) :=
  G33.finish (G33.packCert g24_0 a24_0 e24_0) (by
    intro t ht
    simp [l24_0] at ht)

def g24_1 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 71555327024⟩,
  ⟨37, 31, 10, 20804803056⟩,
  ⟨61, 11, 9, 2186671777297472330⟩,
  ⟨61, 50, 9, 227401621985423408⟩,
  ⟨73, 27, 9, 120606546741086521527⟩,
  ⟨73, 46, 9, 2658639180022775181469⟩,
  ⟨97, 22, 9, 60780976050897307662650967095⟩,
  ⟨97, 75, 9, 81817274408584801207200017408⟩,
  ⟨109, 33, 8, 289392024436859661586592447023136⟩,
  ⟨109, 76, 8, 250539849349475083259616227119616⟩,
  ⟨157, 28, 8, 91411108505647680689564044722291894762435856014⟩,
  ⟨157, 129, 8, 7671697683772651953031208211191619991277011201⟩,
  ⟨181, 19, 8, 2318270811853987115747444463242098646214987756261610564⟩,
  ⟨181, 162, 8, 48662501067352160436090355212018296692052883270864641⟩,
  ⟨193, 81, 8, 801712102682781689760498792791014462517507212690914721861⟩,
  ⟨193, 112, 8, 1185098216333361396935629125511706362289743739060453581722⟩,
  ⟨229, 107, 7, 7459583637595488855558793386108152852975434018669442400042455439056⟩,
  ⟨229, 122, 7, 14325365111663368159642040107555214245232677778546514097859540035622⟩,
  ⟨241, 64, 7, 3057508308089047572379960327530143671644683024464423869896696641297867056⟩]

def l24_1 : List (Nat × Nat) := []

theorem a24_1 : (g24_1).all (G33.approved 24 1 11) = true := by decide +kernel

theorem s24_1_0 : G33.spanB (G33.checked g24_1 l24_1) 0 128 = true := by decide +kernel

theorem s24_1_128 : G33.spanB (G33.checked g24_1 l24_1) 128 128 = true := by decide +kernel

theorem s24_1_256 : G33.spanB (G33.checked g24_1 l24_1) 256 128 = true := by decide +kernel

theorem s24_1_384 : G33.spanB (G33.checked g24_1 l24_1) 384 128 = true := by decide +kernel

theorem s24_1_512 : G33.spanB (G33.checked g24_1 l24_1) 512 128 = true := by decide +kernel

theorem s24_1_640 : G33.spanB (G33.checked g24_1 l24_1) 640 128 = true := by decide +kernel

theorem s24_1_768 : G33.spanB (G33.checked g24_1 l24_1) 768 128 = true := by decide +kernel

theorem s24_1_896 : G33.spanB (G33.checked g24_1 l24_1) 896 128 = true := by decide +kernel

theorem s24_1_1024 : G33.spanB (G33.checked g24_1 l24_1) 1024 128 = true := by decide +kernel

theorem s24_1_1152 : G33.spanB (G33.checked g24_1 l24_1) 1152 128 = true := by decide +kernel

theorem s24_1_1280 : G33.spanB (G33.checked g24_1 l24_1) 1280 128 = true := by decide +kernel

theorem s24_1_1408 : G33.spanB (G33.checked g24_1 l24_1) 1408 128 = true := by decide +kernel

theorem s24_1_1536 : G33.spanB (G33.checked g24_1 l24_1) 1536 128 = true := by decide +kernel

theorem e24_1 : ∀ j, j < 1664 → G33.checked g24_1 l24_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s24_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s24_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s24_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s24_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s24_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s24_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s24_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s24_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s24_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s24_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s24_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s24_1_1408 (by omega) (by omega)
  exact G33.readSpan s24_1_1536 (by omega) (by omega)

theorem shut24_1 : G33.Shut 11 (24, 1) :=
  G33.finish (G33.packCert g24_1 a24_1 e24_1) (by
    intro t ht
    simp [l24_1] at ht)

end QEG
